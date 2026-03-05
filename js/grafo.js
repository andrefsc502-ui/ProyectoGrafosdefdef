// grafo.js (COMPLETO)
// - Editar nodo/arista (Actualizar seleccionado)
// - Importar / Exportar JSON (al importar pide nombre para guardar)
// - Matriz de adyacencia
// - Camino crítico (camino más largo en DAG)
// - Aristas paralelas (A->B y B->A NO se sobreponen)

(() => {
  const canvas = document.getElementById("board");
  const ctx = canvas.getContext("2d");

  const el = (id) => document.getElementById(id);

  const ui = {
    modeSelect: el("modeSelect"),
    modeNode: el("modeNode"),
    modeEdge: el("modeEdge"),
    nodeLabel: el("nodeLabel"),
    nodeColor: el("nodeColor"),
    edgeWeight: el("edgeWeight"),
    edgeColor: el("edgeColor"),
    edgeDirected: el("edgeDirected"),

    updateSelected: el("updateSelected"),
    deleteSelected: el("deleteSelected"),
    clearAll: el("clearAll"),
    genMatrix: el("genMatrix"),
    matrixArea: el("matrixArea"),
    statsArea: el("statsArea"),

    exportGraph: el("exportGraph"),
    importGraphBtn: el("importGraphBtn"),
    importFile: el("importFile"),

    // Camino crítico
    startNode: el("startNode"),
    endNode: el("endNode"),
    onlyCritical: el("onlyCritical"),
    findCritical: el("findCritical"),
    clearCritical: el("clearCritical"),
    criticalOutput: el("criticalOutput"),
  };

  const Mode = Object.freeze({
    SELECT: "select",
    NODE: "node",
    EDGE: "edge",
  });

  // Tamaño de nodo
  const RADIUS = 50;

  // Separación de aristas paralelas (sube si quieres más separación)
  const CURVE_GAP = 50;
  const CURVE_SAMPLES = 14;

  // ===== Estado del grafo =====
  let mode = Mode.SELECT;
  let nodes = [];
  let edges = [];

  let selected = { type: null, id: null };
  let draggingNodeId = null;
  let dragOffset = { x: 0, y: 0 };

  let edgeFromNodeId = null;
  let matrixGenerated = false;

  // Nombre usado al guardar/exportar
  let graphNameForSave = "grafo";

  // Resaltado de camino crítico
  const highlight = {
    nodeIds: new Set(),
    edgeIds: new Set(),
    only: false
  };

  const uid = () => Math.random().toString(16).slice(2) + Date.now().toString(16);

  function sanitizeFilename(name) {
    return String(name || "")
      .replace(/[\\\/:*?"<>|]+/g, "")
      .replace(/\s+/g, " ")
      .trim()
      || "grafo";
  }

  function setMode(next) {
    mode = next;
    ui.modeSelect.classList.toggle("active", mode === Mode.SELECT);
    ui.modeNode.classList.toggle("active", mode === Mode.NODE);
    ui.modeEdge.classList.toggle("active", mode === Mode.EDGE);
    edgeFromNodeId = null;
    draw();
  }

  function clamp(v, min, max) { return Math.max(min, Math.min(max, v)); }

  function getMousePos(evt) {
    const rect = canvas.getBoundingClientRect();
    const scaleX = canvas.width / rect.width;
    const scaleY = canvas.height / rect.height;
    return {
      x: (evt.clientX - rect.left) * scaleX,
      y: (evt.clientY - rect.top) * scaleY,
    };
  }

  function dist(a, b) {
    const dx = a.x - b.x, dy = a.y - b.y;
    return Math.hypot(dx, dy);
  }

  function findNodeAt(p) {
    for (let i = nodes.length - 1; i >= 0; i--) {
      const n = nodes[i];
      if (dist(p, n) <= RADIUS) return n;
    }
    return null;
  }

  function pointToSegmentDistance(p, a, b) {
    const vx = b.x - a.x, vy = b.y - a.y;
    const wx = p.x - a.x, wy = p.y - a.y;
    const c1 = vx * wx + vy * wy;
    if (c1 <= 0) return Math.hypot(p.x - a.x, p.y - a.y);
    const c2 = vx * vx + vy * vy;
    if (c2 <= c1) return Math.hypot(p.x - b.x, p.y - b.y);
    const t = c1 / c2;
    const px = a.x + t * vx, py = a.y + t * vy;
    return Math.hypot(p.x - px, p.y - py);
  }

  // ===== Aristas paralelas: helpers =====
  function orderedPair(id1, id2) {
    return (id1.localeCompare(id2) <= 0) ? [id1, id2] : [id2, id1];
  }

  function getParallelGroup(aId, bId) {
    // aristas NO-bucle entre a y b en cualquier dirección
    return edges
      .filter(e => e.from !== e.to)
      .filter(e =>
        (e.from === aId && e.to === bId) ||
        (e.from === bId && e.to === aId)
      )
      .slice()
      .sort((x, y) => x.id.localeCompare(y.id));
  }

  function getEdgeOffset(edge) {
    if (edge.from === edge.to) return 0;

    const [aId, bId] = orderedPair(edge.from, edge.to);
    const group = getParallelGroup(aId, bId);

    // Solo 1 arista total => recta
    if (group.length <= 1) return 0;

    // Separamos por dirección
    const forward = group.filter(e => e.from === aId && e.to === bId).sort((x,y)=>x.id.localeCompare(y.id));
    const backward = group.filter(e => e.from === bId && e.to === aId).sort((x,y)=>x.id.localeCompare(y.id));

    // Si solo hay aristas de un lado pero varias, también curvamos
    // forward offsets positivos; backward offsets negativos
    function offsetsFor(list, sign) {
      const m = list.length;
      if (m === 0) return new Map();
      const map = new Map();
      const center = (m - 1) / 2;
      for (let i = 0; i < m; i++) {
        // si m==1 y existe el otro sentido, lo curvamos a 1*gap
        // si m==1 y no existe el otro sentido pero group>1, también curvamos
        const base = (m === 1) ? CURVE_GAP : (i - center) * CURVE_GAP;
        map.set(list[i].id, sign * base);
      }
      return map;
    }

    const offF = offsetsFor(forward, +1);
    const offB = offsetsFor(backward, -1);

    // Si el que buscamos es forward/back
    if (offF.has(edge.id)) return offF.get(edge.id);
    if (offB.has(edge.id)) return offB.get(edge.id);

    // fallback
    return 0;
  }

  function quadAt(p0, p1, p2, t) {
    const mt = 1 - t;
    return {
      x: mt * mt * p0.x + 2 * mt * t * p1.x + t * t * p2.x,
      y: mt * mt * p0.y + 2 * mt * t * p1.y + t * t * p2.y,
    };
  }

  function computeCurve(fromNode, toNode, edgeOffset) {
    // start/end recortados según dirección real
    const dx = toNode.x - fromNode.x;
    const dy = toNode.y - fromNode.y;
    const len = Math.hypot(dx, dy) || 1;
    const ux = dx / len;
    const uy = dy / len;

    const start = { x: fromNode.x + ux * RADIUS, y: fromNode.y + uy * RADIUS };
    const end   = { x: toNode.x - ux * RADIUS,   y: toNode.y - uy * RADIUS };

    // Perpendicular FIJA por par (aId->bId) para que A->B y B->A se separen
    const [aId, bId] = orderedPair(fromNode.id, toNode.id);
    const aNode = nodes.find(n => n.id === aId) || fromNode;
    const bNode = nodes.find(n => n.id === bId) || toNode;

    const bx = bNode.x - aNode.x;
    const by = bNode.y - aNode.y;
    const bl = Math.hypot(bx, by) || 1;
    const bux = bx / bl;
    const buy = by / bl;

    const px = -buy;
    const py = bux;

    const mid = { x: (start.x + end.x) / 2, y: (start.y + end.y) / 2 };
    const control = { x: mid.x + px * edgeOffset, y: mid.y + py * edgeOffset };

    return { start, control, end };
  }

  function polylineDistanceToCurve(p, curve) {
    let prev = curve.start;
    let minD = Infinity;
    for (let i = 1; i <= CURVE_SAMPLES; i++) {
      const t = i / CURVE_SAMPLES;
      const cur = quadAt(curve.start, curve.control, curve.end, t);
      const d = pointToSegmentDistance(p, prev, cur);
      if (d < minD) minD = d;
      prev = cur;
    }
    return minD;
  }

  function findEdgeAt(p) {
    const tol = 12;

    for (let i = edges.length - 1; i >= 0; i--) {
      const e = edges[i];
      const from = nodes.find(n => n.id === e.from);
      const to   = nodes.find(n => n.id === e.to);
      if (!from || !to) continue;

      // bucle
      if (e.from === e.to) {
        const loopCenter = { x: from.x + RADIUS * 0.9, y: from.y - RADIUS * 0.9 };
        const loopR = RADIUS * 0.9;
        const d = Math.abs(dist(p, loopCenter) - loopR);
        if (d <= tol) return e;
        continue;
      }

      const offset = getEdgeOffset(e);
      if (offset !== 0) {
        const curve = computeCurve(from, to, offset);
        const d = polylineDistanceToCurve(p, curve);
        if (d <= tol) return e;
      } else {
        const d = pointToSegmentDistance(p, from, to);
        if (d <= tol) return e;
      }
    }

    return null;
  }

  function refreshNodeOptions() {
    const items = nodes.map(n => ({ id: n.id, label: n.label }))
      .sort((a,b) => a.label.localeCompare(b.label, "es"));

    const prevStart = ui.startNode.value;
    const prevEnd = ui.endNode.value;

    ui.startNode.innerHTML = "";
    ui.endNode.innerHTML = "";

    if (items.length === 0) {
      ui.startNode.innerHTML = `<option value="">(sin nodos)</option>`;
      ui.endNode.innerHTML = `<option value="">(sin nodos)</option>`;
      return;
    }

    for (const it of items) {
      const o1 = document.createElement("option");
      o1.value = it.id;
      o1.textContent = it.label;
      ui.startNode.appendChild(o1);

      const o2 = document.createElement("option");
      o2.value = it.id;
      o2.textContent = it.label;
      ui.endNode.appendChild(o2);
    }

    if (items.some(x => x.id === prevStart)) ui.startNode.value = prevStart;
    if (items.some(x => x.id === prevEnd)) ui.endNode.value = prevEnd;

    if (ui.startNode.value === ui.endNode.value && items.length >= 2) {
      ui.endNode.value = items[1].id;
    }
  }

  function clearCriticalHighlight(resetOutput) {
    highlight.nodeIds.clear();
    highlight.edgeIds.clear();
    highlight.only = false;
    ui.onlyCritical.checked = false;
    if (resetOutput) {
      ui.criticalOutput.innerHTML = `<div class="muted">Aún no se calculó el camino crítico.</div>`;
    }
    draw();
  }

  function syncFormFromSelection() {
    if (!selected.type) return;

    if (selected.type === "node") {
      const n = nodes.find(x => x.id === selected.id);
      if (!n) return;
      ui.nodeLabel.value = n.label;
      ui.nodeColor.value = n.color;
    } else if (selected.type === "edge") {
      const e = edges.find(x => x.id === selected.id);
      if (!e) return;
      ui.edgeWeight.value = String(e.weight);
      ui.edgeColor.value = e.color;
      ui.edgeDirected.checked = !!e.directed;
    }
  }

  function addNode(p) {
    const labelInput = ui.nodeLabel.value.trim();
    const autoLabel = `N${nodes.length + 1}`;

    const node = {
      id: uid(),
      x: clamp(p.x, RADIUS, canvas.width - RADIUS),
      y: clamp(p.y, RADIUS, canvas.height - RADIUS),
      label: labelInput || autoLabel,
      color: ui.nodeColor.value,
    };
    nodes.push(node);
    ui.nodeLabel.value = "";

    selected = { type: "node", id: node.id };
    refreshNodeOptions();
    clearCriticalHighlight(false);
    draw();
  }

  function addEdge(fromId, toId) {
    const weight = Number(ui.edgeWeight.value);
    const w = Number.isFinite(weight) ? weight : 1;

    const edge = {
      id: uid(),
      from: fromId,
      to: toId,
      weight: w,
      directed: !!ui.edgeDirected.checked,
      color: ui.edgeColor.value,
    };

    edges.push(edge);
    selected = { type: "edge", id: edge.id };
    edgeFromNodeId = null;

    clearCriticalHighlight(false);
    draw();
  }

  function updateSelectedFromForm() {
    if (!selected.type) {
      alert("Primero selecciona un nodo o una arista para editar.");
      return;
    }

    if (selected.type === "node") {
      const n = nodes.find(x => x.id === selected.id);
      if (!n) return;

      const newLabel = ui.nodeLabel.value.trim();
      if (newLabel) n.label = newLabel;
      n.color = ui.nodeColor.value;

      refreshNodeOptions();
      if (matrixGenerated) renderMatrix();
    }

    if (selected.type === "edge") {
      const e = edges.find(x => x.id === selected.id);
      if (!e) return;

      const weight = Number(ui.edgeWeight.value);
      if (!Number.isFinite(weight)) {
        alert("Peso inválido. Debe ser número.");
        return;
      }
      e.weight = weight;
      e.color = ui.edgeColor.value;
      e.directed = !!ui.edgeDirected.checked;

      if (matrixGenerated) renderMatrix();
    }

    clearCriticalHighlight(false);
    draw();
  }

  function deleteSelected() {
    if (!selected.type) return;

    if (selected.type === "node") {
      const nodeId = selected.id;
      nodes = nodes.filter(n => n.id !== nodeId);
      edges = edges.filter(e => e.from !== nodeId && e.to !== nodeId);
    } else if (selected.type === "edge") {
      edges = edges.filter(e => e.id !== selected.id);
    }

    selected = { type: null, id: null };
    edgeFromNodeId = null;

    refreshNodeOptions();
    clearCriticalHighlight(false);
    if (matrixGenerated) renderMatrix();
    draw();
  }

  function clearAll() {
    nodes = [];
    edges = [];
    selected = { type: null, id: null };
    edgeFromNodeId = null;

    matrixGenerated = false;
    ui.matrixArea.innerHTML = `<div class="muted">Aún no se generó la matriz.</div>`;
    ui.statsArea.innerHTML = `<div class="muted">—</div>`;

    refreshNodeOptions();
    clearCriticalHighlight(true);
    draw();
  }

  // ===== EXPORT / IMPORT =====
  function exportGraph() {
    const raw = prompt("Nombre del archivo (sin .json):", graphNameForSave);
    if (raw === null) return;

    const base = sanitizeFilename(raw);
    graphNameForSave = base;

    const payload = {
      version: 1,
      name: graphNameForSave,
      createdAt: new Date().toISOString(),
      nodes,
      edges
    };

    const text = JSON.stringify(payload, null, 2);
    const blob = new Blob([text], { type: "application/json" });
    const url = URL.createObjectURL(blob);

    const a = document.createElement("a");
    a.href = url;
    a.download = `${graphNameForSave}.json`;
    document.body.appendChild(a);
    a.click();
    a.remove();

    URL.revokeObjectURL(url);
  }

  function safeColor(c, fallback) {
    if (typeof c !== "string") return fallback;
    if (/^#([0-9a-fA-F]{3}|[0-9a-fA-F]{6})$/.test(c)) return c;
    return fallback;
  }

  function importGraphFromObject(obj) {
    if (!obj || typeof obj !== "object") throw new Error("JSON inválido.");

    const inNodes = Array.isArray(obj.nodes) ? obj.nodes : null;
    const inEdges = Array.isArray(obj.edges) ? obj.edges : null;
    if (!inNodes || !inEdges) throw new Error("El JSON debe tener 'nodes' y 'edges'.");

    const nodeMap = new Map();
    const newNodes = inNodes.map((n, idx) => {
      const id = (n && typeof n.id === "string") ? n.id : uid();
      const label = (n && typeof n.label === "string" && n.label.trim()) ? n.label.trim() : `N${idx+1}`;
      const x = clamp(Number(n?.x ?? (200 + idx * 40)), RADIUS, canvas.width - RADIUS);
      const y = clamp(Number(n?.y ?? (200 + idx * 40)), RADIUS, canvas.height - RADIUS);
      const color = safeColor(n?.color, "#2563eb");
      const node = { id, label, x, y, color };
      nodeMap.set(id, true);
      return node;
    });

    const newEdges = [];
    for (const e of inEdges) {
      const from = e?.from;
      const to = e?.to;
      if (typeof from !== "string" || typeof to !== "string") continue;
      if (!nodeMap.has(from) || !nodeMap.has(to)) continue;

      const id = (typeof e?.id === "string") ? e.id : uid();
      const weight = Number(e?.weight ?? 1);
      const w = Number.isFinite(weight) ? weight : 1;

      newEdges.push({
        id,
        from,
        to,
        weight: w,
        directed: !!e?.directed,
        color: safeColor(e?.color, "#0f172a"),
      });
    }

    nodes = newNodes;
    edges = newEdges;

    selected = { type: null, id: null };
    edgeFromNodeId = null;

    matrixGenerated = false;
    ui.matrixArea.innerHTML = `<div class="muted">Aún no se generó la matriz.</div>`;
    ui.statsArea.innerHTML = `<div class="muted">—</div>`;

    refreshNodeOptions();
    clearCriticalHighlight(true);
    draw();
  }

  // ===== DIBUJO =====
  function drawArrowhead(ax, ay, bx, by) {
    const headLen = 14;
    const angle = Math.atan2(by - ay, bx - ax);
    ctx.beginPath();
    ctx.moveTo(bx, by);
    ctx.lineTo(bx - headLen * Math.cos(angle - Math.PI / 7), by - headLen * Math.sin(angle - Math.PI / 7));
    ctx.lineTo(bx - headLen * Math.cos(angle + Math.PI / 7), by - headLen * Math.sin(angle + Math.PI / 7));
    ctx.closePath();
    ctx.fill();
  }

  function isEdgeHighlighted(e) { return highlight.edgeIds.has(e.id); }
  function isNodeHighlighted(n) { return highlight.nodeIds.has(n.id); }

  function drawEdge(e) {
    const from = nodes.find(n => n.id === e.from);
    const to   = nodes.find(n => n.id === e.to);
    if (!from || !to) return;

    if (highlight.only && highlight.edgeIds.size > 0 && !isEdgeHighlighted(e)) return;

    const isSelected = selected.type === "edge" && selected.id === e.id;
    const isHi = isEdgeHighlighted(e);

    ctx.save();

    ctx.strokeStyle = e.color;
    ctx.fillStyle = e.color;
    ctx.lineWidth = isSelected ? 3.6 : 2.2;

    if (isHi) {
      ctx.shadowColor = "rgba(37,99,235,.55)";
      ctx.shadowBlur = 12;
      ctx.lineWidth = 4.6;
    }

    // ===== BUCLE =====
    if (e.from === e.to) {
      const loopCenter = { x: from.x + RADIUS * 0.9, y: from.y - RADIUS * 0.9 };
      const loopR = RADIUS * 0.9;

      ctx.beginPath();
      ctx.arc(loopCenter.x, loopCenter.y, loopR, 0, Math.PI * 2);
      ctx.stroke();

      ctx.shadowBlur = 0;
      ctx.fillStyle = "#0f172a";
      ctx.font = "900 16px system-ui";
      ctx.textAlign = "center";
      ctx.textBaseline = "middle";
      ctx.fillText(String(e.weight), loopCenter.x, loopCenter.y - loopR - 14);

      if (e.directed) {
        ctx.fillStyle = e.color;
        drawArrowhead(loopCenter.x - loopR, loopCenter.y, loopCenter.x, loopCenter.y - loopR);
      }

      ctx.restore();
      return;
    }

    // ===== CURVA SI HAY PARALELAS =====
    const offset = getEdgeOffset(e);

    if (offset !== 0) {
      const curve = computeCurve(from, to, offset);

      ctx.beginPath();
      ctx.moveTo(curve.start.x, curve.start.y);
      ctx.quadraticCurveTo(curve.control.x, curve.control.y, curve.end.x, curve.end.y);
      ctx.stroke();

      if (e.directed) {
        drawArrowhead(curve.control.x, curve.control.y, curve.end.x, curve.end.y);
      }

      // peso en t=0.5
      ctx.shadowBlur = 0;
      const mid = quadAt(curve.start, curve.control, curve.end, 0.5);
      ctx.fillStyle = "#0f172a";
      ctx.font = "900 16px system-ui";
      ctx.textAlign = "center";
      ctx.textBaseline = "middle";
      ctx.fillText(String(e.weight), mid.x, mid.y - 14);

      ctx.restore();
      return;
    }

    // ===== LÍNEA RECTA (si no hay paralelas) =====
    const dx = to.x - from.x;
    const dy = to.y - from.y;
    const len = Math.hypot(dx, dy) || 1;
    const ux = dx / len;
    const uy = dy / len;

    const start = { x: from.x + ux * RADIUS, y: from.y + uy * RADIUS };
    const end   = { x: to.x - ux * RADIUS,   y: to.y - uy * RADIUS };

    ctx.beginPath();
    ctx.moveTo(start.x, start.y);
    ctx.lineTo(end.x, end.y);
    ctx.stroke();

    if (e.directed) drawArrowhead(start.x, start.y, end.x, end.y);

    ctx.shadowBlur = 0;
    const mid = { x: (start.x + end.x) / 2, y: (start.y + end.y) / 2 };
    ctx.fillStyle = "#0f172a";
    ctx.font = "900 16px system-ui";
    ctx.textAlign = "center";
    ctx.textBaseline = "middle";
    ctx.fillText(String(e.weight), mid.x, mid.y - 14);

    ctx.restore();
  }

  function drawNode(n) {
    if (highlight.only && highlight.nodeIds.size > 0 && !isNodeHighlighted(n)) return;

    const isSelected = selected.type === "node" && selected.id === n.id;
    const isEdgeFrom = edgeFromNodeId === n.id && mode === Mode.EDGE;
    const isHi = isNodeHighlighted(n);

    ctx.save();

    if (isSelected || isEdgeFrom || isHi) {
      ctx.beginPath();
      ctx.arc(n.x, n.y, RADIUS + 7, 0, Math.PI * 2);
      ctx.fillStyle = isHi ? "rgba(37,99,235,.12)" : (isEdgeFrom ? "rgba(37,99,235,.14)" : "rgba(15,23,42,.08)");
      ctx.fill();
    }

    ctx.beginPath();
    ctx.arc(n.x, n.y, RADIUS, 0, Math.PI * 2);
    ctx.fillStyle = n.color;
    ctx.fill();

    ctx.lineWidth = isSelected ? 3.2 : 1.6;
    ctx.strokeStyle = isSelected ? "rgba(15,23,42,.70)" : "rgba(15,23,42,.22)";

    if (isHi) {
      ctx.shadowColor = "rgba(37,99,235,.55)";
      ctx.shadowBlur = 12;
      ctx.lineWidth = 3.6;
      ctx.strokeStyle = "rgba(15,23,42,.70)";
    }
    ctx.stroke();

    ctx.shadowBlur = 0;
    ctx.fillStyle = "#ffffff";
    ctx.font = "900 18px system-ui";
    ctx.textAlign = "center";
    ctx.textBaseline = "middle";
    ctx.fillText(n.label, n.x, n.y);

    ctx.restore();
  }

  function draw() {
    ctx.clearRect(0, 0, canvas.width, canvas.height);

    for (const e of edges) drawEdge(e);
    for (const n of nodes) drawNode(n);

    ctx.save();
    ctx.fillStyle = "rgba(15,23,42,.75)";
    ctx.font = "900 14px system-ui";
    const modeLabel =
      mode === Mode.SELECT ? "Modo: Seleccionar/Mover" :
      mode === Mode.NODE   ? "Modo: Agregar Nodo (click para crear)" :
                             "Modo: Agregar Arista (click origen y destino)";
    ctx.fillText(modeLabel, 14, 22);
    ctx.restore();
  }

  // ===== MATRIZ =====
  function normalizeNodeOrder() {
    return nodes.map((n, idx) => ({ ...n, idx }));
  }

  function buildAdjMatrix() {
    const ordered = normalizeNodeOrder();
    const n = ordered.length;

    const indexOf = new Map();
    for (let i = 0; i < n; i++) indexOf.set(ordered[i].id, i);

    const A = Array.from({ length: n }, () => Array.from({ length: n }, () => 0));

    for (const e of edges) {
      const i = indexOf.get(e.from);
      const j = indexOf.get(e.to);
      if (i == null || j == null) continue;

      A[i][j] += e.weight;

      if (!e.directed && i !== j) {
        A[j][i] += e.weight;
      }
    }

    return { A, ordered };
  }

  function computeRowCol(A) {
    const n = A.length;

    const rowSums = Array(n).fill(0);
    const colSums = Array(n).fill(0);
    const rowCounts = Array(n).fill(0);
    const colCounts = Array(n).fill(0);

    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        const v = A[i][j];
        rowSums[i] += v;
        colSums[j] += v;
        if (v !== 0) {
          rowCounts[i] += 1;
          colCounts[j] += 1;
        }
      }
    }

    const maxRowSum = n ? Math.max(...rowSums) : 0;
    const maxColSum = n ? Math.max(...colSums) : 0;
    const maxRowCount = n ? Math.max(...rowCounts) : 0;
    const maxColCount = n ? Math.max(...colCounts) : 0;

    return { rowSums, colSums, rowCounts, colCounts, maxRowSum, maxColSum, maxRowCount, maxColCount };
  }

  function renderMatrix() {
    matrixGenerated = true;

    const { A, ordered } = buildAdjMatrix();
    const n = A.length;

    if (n === 0) {
      ui.matrixArea.innerHTML = `<div class="muted">No hay nodos. Agrega nodos para generar la matriz.</div>`;
      ui.statsArea.innerHTML = `<div class="muted">—</div>`;
      return;
    }

    const stats = computeRowCol(A);

    let html = `<table class="matrix">`;
    html += `<thead><tr><th></th>`;
    for (let j = 0; j < n; j++) html += `<th>${ordered[j].label}</th>`;
    html += `<th class="meta">ΣFila</th><th class="meta">#Fila</th>`;
    html += `</tr></thead><tbody>`;

    for (let i = 0; i < n; i++) {
      html += `<tr>`;
      html += `<td class="rowhdr">${ordered[i].label}</td>`;
      for (let j = 0; j < n; j++) html += `<td>${A[i][j]}</td>`;
      html += `<td class="meta">${stats.rowSums[i]}</td>`;
      html += `<td class="meta">${stats.rowCounts[i]}</td>`;
      html += `</tr>`;
    }

    html += `<tr>`;
    html += `<td class="rowhdr">ΣCol</td>`;
    for (let j = 0; j < n; j++) html += `<td class="meta">${stats.colSums[j]}</td>`;
    html += `<td class="meta">—</td><td class="meta">—</td>`;
    html += `</tr>`;

    html += `<tr>`;
    html += `<td class="rowhdr">#Col</td>`;
    for (let j = 0; j < n; j++) html += `<td class="meta">${stats.colCounts[j]}</td>`;
    html += `<td class="meta">—</td><td class="meta">—</td>`;
    html += `</tr>`;

    html += `</tbody></table>`;
    ui.matrixArea.innerHTML = html;

    ui.statsArea.innerHTML = `
      <div class="item"><div class="k">Máximo contador de filas (#Fila)</div><div class="v">${stats.maxRowCount}</div></div>
      <div class="item"><div class="k">Máximo contador de columnas (#Col)</div><div class="v">${stats.maxColCount}</div></div>
      <div class="item"><div class="k">Máximo valor de fila (ΣFila)</div><div class="v">${stats.maxRowSum}</div></div>
      <div class="item"><div class="k">Máximo valor de columna (ΣCol)</div><div class="v">${stats.maxColSum}</div></div>
    `;
  }

  // ===== CAMINO CRÍTICO (DAG) =====
  function validateForCriticalPath(startId, endId) {
    if (!startId || !endId) return { ok: false, msg: "Selecciona nodo inicio y nodo fin." };
    if (startId === endId) return { ok: false, msg: "Inicio y fin deben ser diferentes." };
    if (nodes.length < 2) return { ok: false, msg: "Debes tener al menos 2 nodos." };
    if (edges.length === 0) return { ok: false, msg: "Debes tener aristas para calcular camino crítico." };

    const undirected = edges.find(e => !e.directed);
    if (undirected) return { ok: false, msg: "Condición fallida: el grafo debe ser dirigido (todas las aristas deben ser dirigidas)." };

    const neg = edges.find(e => e.weight < 0);
    if (neg) return { ok: false, msg: "Condición fallida: los pesos deben ser no negativos (>= 0)." };

    const adj = new Map();
    const indeg = new Map();
    for (const n of nodes) {
      adj.set(n.id, []);
      indeg.set(n.id, 0);
    }

    for (const e of edges) {
      if (e.from === e.to) return { ok: false, msg: "Condición fallida: hay un bucle (ciclo). Un DAG no puede tener ciclos." };
      adj.get(e.from).push({ to: e.to, w: e.weight, edgeId: e.id });
      indeg.set(e.to, indeg.get(e.to) + 1);
    }

    const q = [];
    for (const [id, d] of indeg.entries()) if (d === 0) q.push(id);

    const topo = [];
    while (q.length) {
      const u = q.shift();
      topo.push(u);
      for (const nx of adj.get(u)) {
        const v = nx.to;
        indeg.set(v, indeg.get(v) - 1);
        if (indeg.get(v) === 0) q.push(v);
      }
    }

    if (topo.length !== nodes.length) {
      return { ok: false, msg: "Condición fallida: el grafo tiene ciclos (no es DAG)." };
    }

    return { ok: true, topo, adj };
  }

  function findCriticalPath() {
    const startId = ui.startNode.value;
    const endId = ui.endNode.value;

    const val = validateForCriticalPath(startId, endId);
    if (!val.ok) {
      ui.criticalOutput.innerHTML = `<div class="muted"><b>Error:</b> ${val.msg}</div>`;
      clearCriticalHighlight(false);
      return;
    }

    const { topo, adj } = val;

    const distMap = new Map();
    const predNode = new Map();
    const predEdge = new Map();

    for (const n of nodes) distMap.set(n.id, Number.NEGATIVE_INFINITY);
    distMap.set(startId, 0);

    for (const u of topo) {
      const du = distMap.get(u);
      if (du === Number.NEGATIVE_INFINITY) continue;
      for (const nx of adj.get(u)) {
        const v = nx.to;
        const cand = du + nx.w;
        if (cand > distMap.get(v)) {
          distMap.set(v, cand);
          predNode.set(v, u);
          predEdge.set(v, nx.edgeId);
        }
      }
    }

    const best = distMap.get(endId);
    if (best === Number.NEGATIVE_INFINITY) {
      ui.criticalOutput.innerHTML = `<div class="muted"><b>Error:</b> No existe camino desde el inicio al fin.</div>`;
      clearCriticalHighlight(false);
      return;
    }

    const pathNodes = [];
    const pathEdges = [];
    let cur = endId;

    pathNodes.push(cur);
    while (cur !== startId) {
      const p = predNode.get(cur);
      if (!p) break;
      const eId = predEdge.get(cur);
      pathEdges.push(eId);
      cur = p;
      pathNodes.push(cur);
    }
    pathNodes.reverse();
    pathEdges.reverse();

    highlight.nodeIds = new Set(pathNodes);
    highlight.edgeIds = new Set(pathEdges);
    highlight.only = !!ui.onlyCritical.checked;

    const labelOf = (id) => nodes.find(n => n.id === id)?.label ?? id;
    const labels = pathNodes.map(labelOf).join(" → ");

    ui.criticalOutput.innerHTML = `
      <div style="display:grid; gap:8px;">
        <div><b>Camino crítico encontrado</b></div>
        <div class="muted"><b>Longitud total:</b> ${best}</div>
        <div class="muted"><b>Ruta:</b> ${labels}</div>
        <div class="muted">En la pizarra se resaltó el camino crítico${highlight.only ? " (mostrando solo ese camino)." : "."}</div>
      </div>
    `;

    draw();
  }

  // ===== EVENTOS UI =====
  ui.modeSelect.addEventListener("click", () => setMode(Mode.SELECT));
  ui.modeNode.addEventListener("click", () => setMode(Mode.NODE));
  ui.modeEdge.addEventListener("click", () => setMode(Mode.EDGE));

  ui.updateSelected.addEventListener("click", updateSelectedFromForm);
  ui.deleteSelected.addEventListener("click", deleteSelected);

  ui.clearAll.addEventListener("click", () => {
    if (confirm("¿Seguro que quieres limpiar toda la pizarra?")) clearAll();
  });

  ui.genMatrix.addEventListener("click", renderMatrix);

  ui.exportGraph.addEventListener("click", exportGraph);

  ui.importGraphBtn.addEventListener("click", () => ui.importFile.click());
  ui.importFile.addEventListener("change", async () => {
    const file = ui.importFile.files?.[0];
    ui.importFile.value = "";
    if (!file) return;

    try {
      const text = await file.text();
      const obj = JSON.parse(text);

      const fileBase = sanitizeFilename((file.name || "grafo").replace(/\.json$/i, ""));
      const suggested = sanitizeFilename(obj?.name || fileBase || graphNameForSave);

      const rawName = prompt("Nombre para este grafo (se usará al exportar):", suggested);
      if (rawName !== null) {
        graphNameForSave = sanitizeFilename(rawName);
      } else {
        graphNameForSave = suggested;
      }

      importGraphFromObject(obj);
      alert("Grafo importado correctamente.");
    } catch (err) {
      alert("No se pudo importar. Verifica que sea un JSON válido.\n" + String(err?.message ?? err));
    }
  });

  ui.findCritical.addEventListener("click", findCriticalPath);
  ui.clearCritical.addEventListener("click", () => clearCriticalHighlight(true));
  ui.onlyCritical.addEventListener("change", () => {
    highlight.only = !!ui.onlyCritical.checked;
    draw();
  });

  // ===== EVENTOS CANVAS =====
  canvas.addEventListener("mousedown", (evt) => {
    const p = getMousePos(evt);
    const n = findNodeAt(p);

    if (mode === Mode.SELECT) {
      if (n) {
        selected = { type: "node", id: n.id };
        draggingNodeId = n.id;
        dragOffset.x = p.x - n.x;
        dragOffset.y = p.y - n.y;
        syncFormFromSelection();
        draw();
        return;
      }
      const e = findEdgeAt(p);
      if (e) {
        selected = { type: "edge", id: e.id };
        syncFormFromSelection();
        draw();
        return;
      }
      selected = { type: null, id: null };
      draw();
    }
  });

  canvas.addEventListener("mousemove", (evt) => {
    if (!draggingNodeId) return;
    if (mode !== Mode.SELECT) return;

    const p = getMousePos(evt);
    const n = nodes.find(x => x.id === draggingNodeId);
    if (!n) return;

    n.x = clamp(p.x - dragOffset.x, RADIUS, canvas.width - RADIUS);
    n.y = clamp(p.y - dragOffset.y, RADIUS, canvas.height - RADIUS);

    clearCriticalHighlight(false);
    draw();
  });

  canvas.addEventListener("mouseup", () => { draggingNodeId = null; });
  canvas.addEventListener("mouseleave", () => { draggingNodeId = null; });

  canvas.addEventListener("click", (evt) => {
    const p = getMousePos(evt);

    if (mode === Mode.NODE) {
      addNode(p);
      return;
    }

    if (mode === Mode.EDGE) {
      const n = findNodeAt(p);
      if (!n) return;

      if (!edgeFromNodeId) {
        edgeFromNodeId = n.id;
        selected = { type: "node", id: n.id };
        syncFormFromSelection();
        draw();
        return;
      }

      addEdge(edgeFromNodeId, n.id);
      syncFormFromSelection();
      return;
    }

    if (mode === Mode.SELECT) {
      const n = findNodeAt(p);
      if (n) { selected = { type: "node", id: n.id }; syncFormFromSelection(); draw(); return; }

      const e = findEdgeAt(p);
      if (e) { selected = { type: "edge", id: e.id }; syncFormFromSelection(); draw(); return; }

      selected = { type: null, id: null };
      draw();
    }
  });

  // ===== INIT =====
  refreshNodeOptions();
  setMode(Mode.SELECT);
  draw();
})();