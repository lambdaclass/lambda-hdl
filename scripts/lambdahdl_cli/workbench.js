"use strict";
const { results, description, rejected, routing } = JSON.parse(
  document.getElementById("data").textContent,
);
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
function label(r) {
  if (r.settings.selection === "one-hot") return "One-hot decoder";
  if (r.settings.selection === "mux-tree") return "Balanced mux";
  return r.name === "reference" ? "Reference" : r.name;
}
function variant(r) {
  return r.settings.address_order
    ? r.settings.address_order + " select"
    : r === baseline
      ? "Baseline RTL"
      : "Verified alternative";
}
const baseline = results.find((r) => r.name === "reference");
const drawing = byId("drawing");
let current = baseline,
  mode = "cluster",
  view,
  drag;
const hiddenLayers = new Set();
const delta = (a, b) => (b ? (((a - b) / b) * 100).toFixed(1) + "%" : "—");
function choose(r) {
  current = r;
  byId("selected").textContent = label(r);
  byId("settings").textContent = Object.values(r.settings).join(" · ") || "";
  byId("drawtitle").textContent = label(r) + " / " + variant(r);
  byId("metrics").replaceChildren();
  for (const [k, v] of [
    ["Mapped area", r.cost.cell_area.toFixed(3) + " µm²"],
    ["Post-route delay", r.cost.extracted_delay_ps.toFixed(2) + " ps"],
    [
      "Delay vs. reference",
      r === baseline
        ? "Baseline"
        : delta(r.cost.extracted_delay_ps, baseline.cost.extracted_delay_ps),
    ],
  ]) {
    byId("metrics").append(el("dt", k), el("dd", v));
  }
  byId("endpoints").textContent = r.start + " → " + r.end;
  byId("arrivals").replaceChildren(
    ...r.path.map(([p, t]) => el("li", p + " · " + t.toFixed(2) + " ps")),
  );
  byId("files").replaceChildren(
    byId("art-" + r.folder).content.cloneNode(true),
  );
  document
    .querySelectorAll(".choice")
    .forEach((b) =>
      b.setAttribute("aria-pressed", b.dataset.folder === r.folder),
    );
  document
    .querySelectorAll("#table tr")
    .forEach((tr) =>
      tr.classList.toggle("active", tr.dataset.folder === r.folder),
    );
  draw();
  fit();
}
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
    const highlighted = byId("path-cells").checked && pathCells.has(id);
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
  const layers = new Map();
  for (const layer of [
    ...new Set([...wires, ...vias].map((w) => w[1])),
  ].sort()) {
    const group = shape(
      "g",
      { stroke: colors[layer] || "#bbb", fill: "none" },
      g,
    );
    layers.set(layer, group);
    if (hiddenLayers.has(layer)) group.style.display = "none";
  }
  for (const [net, layer, points] of wires) {
    shape(
      "polyline",
      {
        points: points.map((pt) => pt.join(",")).join(" "),
        "stroke-width": units * 0.075,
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
          y2 - y > x2 - x ? `rotate(-90 ${(x + x2) / 2} ${-(y + y2) / 2})` : "",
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
    txt.textContent = master;
  }
  byId("layers").replaceChildren();
  for (const [layer, group] of layers) {
    const b = el("button", undefined, "layer");
    const i = el("i");
    i.style.background = colors[layer];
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
  const pad = Math.max(x2 - x, y2 - y) * (mode === "cluster" ? 0.065 : 0.04);
  view = [x - pad, -y2 - pad, x2 - x + 2 * pad, y2 - y + 2 * pad];
  applyView();
  for (const key of ["cluster", "die"])
    byId(key).setAttribute("aria-pressed", mode === key);
}
function zoom(scale) {
  const [x, y, w, h] = view;
  const width = w * scale;
  if (
    width < current.geometry.units * 0.15 ||
    width > (current.geometry.die[2] - current.geometry.die[0]) * 5
  )
    return;
  view = [x + (w - width) / 2, y + (h * (1 - scale)) / 2, width, h * scale];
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
byId("summary").textContent =
  results.length +
  " distinct routed layouts · " +
  results.filter((r) => r.frontier).length +
  " on the frontier";
if (routing) {
  byId("contract").textContent =
    "Four-input routing contract. For selector values 0, 1, 2, 3 the required sources are pins " +
    routing.contract.join(", ") +
    ", respectively.";
  byId("contract").hidden = false;
  const panel = byId("rejections");
  panel.hidden = false;
  panel.querySelector("summary").textContent =
    routing.rejectedWirings.length +
    " rejected wirings · " +
    routing.acceptedWirings.length +
    " legal wirings";
  const select = el("select");
  select.setAttribute("aria-label", "Select a rejected wiring");
  const witness = el("p");
  routing.rejectedWirings.forEach((row, i) => {
    const option = el(
      "option",
      (row.swap ? "Swapped" : "Natural") +
        " select · leaves " +
        row.leaves.join(", "),
    );
    option.value = String(i);
    select.append(option);
  });
  select.onchange = () => {
    const row = routing.rejectedWirings[select.selectedIndex];
    witness.textContent =
      "Selector " +
      row.selector +
      " would connect pin " +
      row.actual +
      ". The contract requires pin " +
      row.expected +
      ".";
  };
  select.onchange();
  byId("attempts").append(select, witness);
} else if (description) {
  byId("contract").textContent = description;
  byId("contract").hidden = false;
}
if (rejected.length) {
  const panel = byId("rejections");
  panel.hidden = false;
  panel.querySelector("summary").textContent =
    rejected.length + " rejected proposals";
  for (const attempt of rejected) {
    const row = el("details");
    row.append(el("summary", "Trial " + attempt.trial + " · " + attempt.stage));
    if (attempt.settings)
      row.append(
        el(
          "p",
          Object.entries(attempt.settings)
            .map(([k, v]) => k + " = " + v)
            .join(" · "),
        ),
      );
    const detail = attempt.detail || "";
    // Summarize only a concrete mux goal present in the recorded Lean diagnostic.
    const mismatch = detail.match(
      /sel = (\d+)#2\s+⊢ eval (\S+) \(pin (\d+)\) = eval \2 \(pin (\d+)\)/u,
    );
    if (attempt.stage === "lean" && mismatch && mismatch[3] !== mismatch[4]) {
      row.append(
        el(
          "p",
          "Selector " +
            mismatch[1] +
            " routes pin " +
            mismatch[3] +
            ". The contract requires pin " +
            mismatch[4] +
            ".",
        ),
      );
    }
    row.append(el("pre", detail));
    byId("attempts").append(row);
  }
}
byId("count").textContent = results.length;
for (const r of results) {
  const choice = el("button", undefined, "choice");
  choice.dataset.folder = r.folder;
  choice.onclick = () => choose(r);
  const info = el("span");
  info.append(el("strong", label(r)), el("small", variant(r)));
  choice.append(el("span", r === baseline ? "◇" : "⑂", "symbol"), info);
  byId("choices").append(choice);
  const tr = el("tr");
  tr.dataset.folder = r.folder;
  const th = el("th");
  const pick = el("button", undefined, "pick");
  pick.append(
    el("span", undefined, "indicator" + (r.frontier ? " onfront" : "")),
    label(r) +
      (r.settings.address_order ? " · " + r.settings.address_order : ""),
  );
  pick.onclick = () => choose(r);
  th.append(pick);
  tr.append(th);
  tr.append(
    el("td", r.cost.cell_area.toFixed(3)),
    el("td", r.pre_route.abc_delay_ps.toFixed(2)),
    el("td", r.cost.extracted_delay_ps.toFixed(2)),
    el(
      "td",
      r === baseline
        ? "Baseline"
        : delta(r.cost.extracted_delay_ps, baseline.cost.extracted_delay_ps),
      r.cost.extracted_delay_ps < baseline.cost.extracted_delay_ps
        ? "gain"
        : "",
    ),
  );
  byId("table").append(tr);
}
byId("path-cells").onchange = draw;
for (const [title, metric, secondary, digits, unit] of [
  ["Lowest mapped cell area", "cell_area", "extracted_delay_ps", 3, "µm²"],
  ["Fastest layout", "extracted_delay_ps", "cell_area", 2, "ps"],
]) {
  // Break ties using the other measured cost so the shortcut selects a frontier design.
  const best = results.reduce((a, b) =>
    b.cost[metric] < a.cost[metric] ||
    (b.cost[metric] === a.cost[metric] && b.cost[secondary] < a.cost[secondary])
      ? b
      : a,
  );
  const pick = el("button", undefined, "highlight");
  pick.append(
    el("small", title),
    el("strong", best.cost[metric].toFixed(digits) + " " + unit),
    el(
      "span",
      label(best) +
        (best.settings.address_order
          ? " · " + best.settings.address_order
          : ""),
    ),
  );
  const tied = results.filter((r) => r.cost[metric] === best.cost[metric]);
  if (tied.length > 1) {
    const criterion =
      secondary === "cell_area" ? "mapped area" : "routed delay";
    pick.append(el("small", tied.length + " tied · selected by " + criterion));
  }
  pick.onclick = () => choose(best);
  byId("highlights").append(pick);
}
choose(baseline);
