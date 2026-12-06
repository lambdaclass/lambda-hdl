"use strict";
const byId = (id) => document.getElementById(id);
const colors = {
  metal1: "#edbd76",
  metal2: "#65d9ca",
  metal3: "#bd9aed",
  metal4: "#ed8c9f",
  metal5: "#82b6f1",
  metal6: "#b9df86",
};
const svgNS = "http://www.w3.org/2000/svg";
function el(tag, text, cls) {
  const n = document.createElement(tag);
  if (text !== undefined) n.textContent = text;
  if (cls) n.className = cls;
  return n;
}
function shape(tag, attrs, parent, title) {
  const n = document.createElementNS(svgNS, tag);
  for (const [key, value] of Object.entries(attrs)) n.setAttribute(key, value);
  parent.append(n);
  if (title) shape("title", {}, n).textContent = title;
  return n;
}

function layerColor(layer) {
  const digits = layer.match(/(\d+)$/);
  return (
    colors[layer] ||
    (layer === "li1" ? "#aec6e4" : colors["metal" + digits?.[1]]) ||
    "#cad0af"
  );
}

function layoutInspector() {
  const drawing = byId("drawing");
  let current,
    mode = "die",
    view,
    drag;
  const hiddenLayers = new Set();
  function draw() {
    drawing.replaceChildren();
    const { die, cells, wires, vias, units } = current.geometry;
    const g = shape("g", { transform: "scale(1,-1)" }, drawing);
    shape(
      "rect",
      {
        x: die[0],
        y: die[1],
        width: die[2] - die[0],
        height: die[3] - die[1],
        fill: "none",
        stroke: "#677883",
        "vector-effect": "non-scaling-stroke",
      },
      g,
    );
    const pathCells = new Set(
      current.path.map(([pin]) => pin.slice(0, pin.lastIndexOf("/"))),
    );
    for (const [id, master, x, y, x2, y2] of cells) {
      const highlighted = byId("path-cells")?.checked && pathCells.has(id);
      shape(
        "rect",
        {
          x,
          y,
          width: x2 - x,
          height: y2 - y,
          fill: highlighted ? "#755c30" : "#304958",
          stroke: highlighted ? "#ffcd76" : "#869fae",
          "stroke-width": units * 0.025,
        },
        g,
        id + " · " + master,
      );
    }
    const critical = new Set(
      byId("path-cells")?.checked ? current.path_nets : [],
    );
    const layers = new Map();
    for (const layer of [
      ...new Set([...wires, ...vias].map((w) => w[1])),
    ].sort()) {
      const group = shape(
        "g",
        { stroke: layerColor(layer) || "#bbb", fill: "none" },
        g,
      );
      layers.set(layer, group);
      if (hiddenLayers.has(layer)) group.style.display = "none";
    }
    for (const [net, layer, points] of wires) {
      shape(
        "polyline",
        {
          stroke: critical.has(net) ? "#ffd378" : layerColor(layer),
          opacity: critical.size && !critical.has(net) ? 0.23 : 1,
          points: points.map((pt) => pt.join(",")).join(" "),
          "stroke-width": critical.has(net) ? 2.5 : 1.4,
          "vector-effect": "non-scaling-stroke",
          "stroke-linecap": "square",
        },
        layers.get(layer),
        net + " · " + layer,
      );
    }
    for (const [net, layer, [x, y]] of vias) {
      shape(
        "rect",
        {
          x: x - units * 0.06,
          y: y - units * 0.06,
          width: units * 0.12,
          height: units * 0.12,
          fill: "#d9e0d9",
          "stroke-width": units * 0.025,
        },
        layers.get(layer),
        net + " · via",
      );
    }
    for (const [id, master, x, y, x2, y2] of cells) {
      const txt = shape(
        "text",
        {
          x: (x + x2) / 2,
          y: -(y + y2) / 2,
          fill: "#e7edf0",
          "text-anchor": "middle",
          "dominant-baseline": "central",
          transform:
            y2 - y > x2 - x
              ? `rotate(-90 ${(x + x2) / 2} ${-(y + y2) / 2})`
              : "",
          "font-family": "monospace",
          "font-size": Math.min(
            units * 0.37,
            (Math.max(x2 - x, y2 - y) / Math.max(master.length, 1)) * 1.45,
          ),
          stroke: "#142028",
          "stroke-width": units * 0.04,
          "paint-order": "stroke",
        },
        drawing,
      );
      txt.classList.add("cell-name");
      txt.textContent = master;
    }
    for (const [name, x, y] of current.geometry.pins) {
      shape(
        "circle",
        { cx: x, cy: -y, r: units * 0.38, fill: "#a9ecc4" },
        drawing,
        name,
      );
      const left = x < (die[0] + die[2]) / 2;
      const t = shape(
        "text",
        {
          x: x + (left ? -1 : 1) * units,
          y: -y,
          "text-anchor": left ? "end" : "start",
          "dominant-baseline": "middle",
          fill: "#c2f2d5",
          "font-size": units * 1.45,
        },
        drawing,
      );
      t.classList.add("pin-name");
      t.textContent = name;
    }
    byId("layers").replaceChildren();
    for (const [layer, group] of layers) {
      const b = el("button", undefined, "layer");
      const i = el("i");
      i.style.background = layerColor(layer);
      b.append(i, layer.replace("metal", "M"));
      b.setAttribute("aria-label", "Show " + layer);
      b.setAttribute("aria-pressed", !hiddenLayers.has(layer));
      b.onclick = () => {
        const visible = hiddenLayers.delete(layer);
        if (!visible) hiddenLayers.add(layer);
        group.style.display = visible ? "" : "none";
        b.setAttribute("aria-pressed", visible);
      };
      byId("layers").append(b);
    }
  }
  function applyView() {
    drawing.setAttribute("viewBox", view.join(" "));
    const scale = drawing.getScreenCTM()?.a || 0;
    if (scale)
      drawing
        .querySelectorAll(".pin-name")
        .forEach((t) => t.setAttribute("font-size", 11 / scale));
    drawing.querySelectorAll(".cell-name").forEach((t) => {
      const px = scale * Number(t.getAttribute("font-size"));
      t.style.display = px >= 11 && px <= 32 ? "" : "none";
    });
  }
  function fit() {
    const geom = current.geometry;
    let [x, y, x2, y2] = geom.die;
    if (mode === "cluster" && geom.cells.length) {
      [x, y, x2, y2] = geom.cells[0].slice(2);
      for (const c of geom.cells) {
        x = Math.min(x, c[2]);
        y = Math.min(y, c[3]);
        x2 = Math.max(x2, c[4]);
        y2 = Math.max(y2, c[5]);
      }
    }
    const pad = Math.max(x2 - x, y2 - y) * (mode === "cluster" ? 0.16 : 0.13);
    view = [x - pad, -y2 - pad, x2 - x + 2 * pad, y2 - y + 2 * pad];
    applyView();
    for (const key of ["cluster", "die"])
      byId(key).setAttribute("aria-pressed", mode === key);
  }
  function zoom(scale, anchor) {
    const [x, y, w, h] = view;
    const width = w * scale;
    if (
      width < current.geometry.units * 0.15 ||
      width > (current.geometry.die[2] - current.geometry.die[0]) * 5
    )
      return;
    const cx = anchor?.x ?? x + w / 2,
      cy = anchor?.y ?? y + h / 2;
    view = [cx + (x - cx) * scale, cy + (y - cy) * scale, width, h * scale];
    applyView();
  }
  for (const key of ["cluster", "die"])
    byId(key).onclick = () => {
      mode = key;
      fit();
    };
  byId("plus").onclick = () => zoom(0.75);
  byId("minus").onclick = () => zoom(1 / 0.75);
  byId("reset").onclick = fit;
  drawing.addEventListener(
    "wheel",
    (e) => {
      e.preventDefault();
      zoom(
        e.deltaY < 0 ? 0.85 : 1 / 0.85,
        new DOMPoint(e.clientX, e.clientY).matrixTransform(
          drawing.getScreenCTM().inverse(),
        ),
      );
    },
    { passive: false },
  );
  drawing.ondblclick = fit;
  drawing.onpointerup = (e) => {
    if (!drag || Math.hypot(e.clientX - drag[0], e.clientY - drag[1]) > 4)
      return;
    const title = document
      .elementFromPoint(e.clientX, e.clientY)
      ?.querySelector("title");
    if (title) byId("picked").textContent = title.textContent;
  };

  drawing.onpointerdown = (e) => {
    if (e.button !== 0) return;
    drag = [e.clientX, e.clientY, ...view];
    drawing.setPointerCapture(e.pointerId);
  };
  drawing.onpointermove = (e) => {
    if (!drag) return;
    const scale = drawing.getScreenCTM().a;
    view = [
      drag[2] - (e.clientX - drag[0]) / scale,
      drag[3] - (e.clientY - drag[1]) / scale,
      drag[4],
      drag[5],
    ];
    applyView();
  };
  drawing.onlostpointercapture = () => {
    drag = null;
  };

  return {
    show(row) {
      current = row;
      draw();
      fit();
    },
    redraw() {
      draw();
      applyView();
    },
  };
}
