"use strict";
const { results, description, rejected, routing, platform } = JSON.parse(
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
  mode = "die",
  view,
  drag;
const hiddenLayers = new Set();
const delta = (a, b) => (b ? (((a - b) / b) * 100).toFixed(1) + "%" : "—");
function choose(r) {
  current = r;
  byId("picked").textContent = "";
  byId("selected").textContent = label(r);
  byId("settings").textContent = Object.values(r.settings).join(" · ") || "";
  byId("drawtitle").textContent = label(r) + " / " + variant(r);
  byId("metrics").replaceChildren();
  for (const [k, v] of [
    [
      "Lean evidence",
      r === baseline ? "Reference expression" : "Equivalence proof",
    ],
    ["Placed cells", r.geometry.cells.length],
    ["Signal wire length", r.geometry.wire_um + " µm"],
    ["Signal vias", r.geometry.vias.length],
    ["Routing time", r.routing_seconds + " s"],
    [
      "Detailed-router DRC",
      r.routing_drc === null ? "Unrecorded" : r.routing_drc + " violations",
    ],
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
  const critical = new Set(byId("path-cells").checked ? current.path_nets : []);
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
        stroke: critical.has(net) ? "#ffd378" : colors[layer],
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
  if (!drag || Math.hypot(e.clientX - drag[0], e.clientY - drag[1]) > 4) return;
  const title = document
    .elementFromPoint(e.clientX, e.clientY)
    ?.querySelector("title");
  if (title) byId("picked").textContent = title.textContent;
};
byId("platform").textContent = platform;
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
  const filter = el("select");
  filter.setAttribute("aria-label", "Filter by failing selector");
  for (const text of [
    "All failing selectors",
    "Selector 0",
    "Selector 1",
    "Selector 2",
    "Selector 3",
  ])
    filter.append(el("option", text));
  filter.onchange = () => {
    const i = filter.selectedIndex - 1;
    for (const o of select.options)
      o.hidden =
        i >= 0 && routing.rejectedWirings[Number(o.value)].selector !== i;
    const first = Array.from(select.options).find((o) => !o.hidden);
    if (first) {
      select.value = first.value;
      select.onchange();
    } else witness.textContent = "No failures for this selector.";
  };
  byId("attempts").append(filter);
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
  tr.append(
    el("td", r.geometry.cells.length),
    el("td", r.geometry.wire_um.toFixed(1)),
    el("td", r.geometry.vias.length),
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

if (routing) {
  byId("wiring").hidden = false;
  let swapped = false;
  let leaves = routing.contract.slice();
  function updateWiring() {
    const matches = (r) =>
      r.swap === swapped && r.leaves.every((v, i) => v === leaves[i]);
    const failure = routing.rejectedWirings.find(matches);
    const valid = routing.acceptedWirings.some(matches);
    const trace = byId("trace");
    trace.dataset.broken = !!failure;
    trace.textContent = failure
      ? `Recorded witness · selector ${failure.selector}, pins ${(1 << failure.expected).toString(2).padStart(4, "0")} · expected pin ${failure.expected} (1), got pin ${failure.actual} (0)`
      : valid
        ? `Proved in this run · leaves [${leaves.join(", ")}] · all input values`
        : "Evidence unavailable";
    const pins = byId("signal-pins");
    const active = failure?.expected ?? routing.contract[1];
    const selected = failure?.actual ?? active;
    pins.replaceChildren();
    for (let i = 0; i < 4; i++) {
      const pin = el("span", "pin " + i + " · " + Number(i === active));
      if (i === active) pin.className = "driven";
      if (i === selected) pin.classList.add("connected");
      pins.append(pin);
    }
    pins.append(el("strong", "→ out " + Number(selected === active)));
    byId("repair").disabled = !failure;
    byId("swap").setAttribute("aria-pressed", swapped);
  }
  byId("swap").onclick = () => {
    swapped = !swapped;
    updateWiring();
  };
  byId("repair").onclick = () => {
    leaves = routing.acceptedWirings
      .find((r) => r.swap === swapped)
      .leaves.slice();
    updateWiring();
  };
  updateWiring();
}

function comparisonPanel(initial) {
  const panel = el("div"),
    select = el("select");
  select.setAttribute("aria-label", "Comparison implementation");
  results.forEach((r) =>
    select.append(el("option", label(r) + " · " + variant(r))),
  );
  select.selectedIndex = results.indexOf(initial);
  const svg = document.createElementNS(svgNS, "svg");
  const caption = el("p");
  function render() {
    const r = results[select.selectedIndex],
      geo = r.geometry;
    const [x, y, x2, y2] = baseline.geometry.die;
    svg.replaceChildren();
    if (!svg.hasAttribute("viewBox"))
      svg.setAttribute("viewBox", [x, -y2, x2 - x, y2 - y].join(" "));
    for (const [, , a, b, c, d] of geo.cells)
      shape(
        "rect",
        { x: a, y: -d, width: c - a, height: d - b, fill: "#81949d" },
        svg,
      );
    const path = new Set(r.path_nets);
    for (const [net, layer, pts] of geo.wires) {
      shape(
        "polyline",
        {
          points: pts.map(([a, b]) => a + "," + -b).join(" "),
          fill: "none",
          stroke: path.has(net) ? "#ffcf76" : colors[layer],
          opacity: path.has(net) ? 1 : 0.38,
          "stroke-width": path.has(net) ? 2 : 1,
          "vector-effect": "non-scaling-stroke",
        },
        svg,
        net,
      );
    }
    caption.textContent =
      r.cost.cell_area.toFixed(3) +
      " µm² · " +
      r.cost.extracted_delay_ps.toFixed(2) +
      " ps · " +
      r.start +
      " → " +
      r.end;
  }
  select.onchange = render;
  panel.append(select, svg, caption);
  byId("pair").append(panel);
  render();
}
// Identical view boxes keep die coordinates aligned across the two implementations.
function compareZoom(event) {
  event.preventDefault();
  const svg = event.currentTarget;
  const point = new DOMPoint(event.clientX, event.clientY).matrixTransform(
    svg.getScreenCTM().inverse(),
  );
  const v = svg.viewBox.baseVal,
    k = event.deltaY < 0 ? 0.8 : 1.25;
  const die = baseline.geometry.die;
  const width = die[2] - die[0];
  if (v.width * k < width / 80 || v.width * k > width * 2) return;
  const box = [
    point.x + (v.x - point.x) * k,
    point.y + (v.y - point.y) * k,
    v.width * k,
    v.height * k,
  ].join(" ");
  document
    .querySelectorAll("#pair svg")
    .forEach((s) => s.setAttribute("viewBox", box));
}
comparisonPanel(baseline);
comparisonPanel(
  results.reduce((a, b) =>
    a.cost.extracted_delay_ps < b.cost.extracted_delay_ps ? a : b,
  ),
);
for (const svg of document.querySelectorAll("#pair svg")) {
  svg.addEventListener("wheel", compareZoom, { passive: false });
  svg.ondblclick = () =>
    document.querySelectorAll("#pair select").forEach((s) => {
      s.nextElementSibling.removeAttribute("viewBox");
      s.onchange();
    });
}
const chart = byId("pareto");
chart.setAttribute("viewBox", "0 0 450 144");
function axis(key, start, end) {
  const values = results.map((r) => r.cost[key]),
    lo = Math.min(...values),
    hi = Math.max(...values);
  return (v) =>
    lo === hi
      ? (start + end) / 2
      : start + ((v - lo) * (end - start)) / (hi - lo);
}
const px = axis("cell_area", 68, 405),
  py = axis("extracted_delay_ps", 103, 26);
shape(
  "path",
  { d: "M45 16 V113 H420", stroke: "#697881", fill: "none" },
  chart,
);
shape("text", { x: 4, y: 13 }, chart).textContent = "Routed delay (ps)";
shape("text", { x: 304, y: 139 }, chart).textContent = "Cell area (µm²)";
const coords = (r) => [px(r.cost.cell_area), py(r.cost.extracted_delay_ps)];
shape(
  "polyline",
  {
    points: results
      .filter((r) => r.frontier)
      .sort((a, b) => a.cost.cell_area - b.cost.cell_area)
      .map(coords)
      .join(" "),
    stroke: "#a9ecc4",
    fill: "none",
  },
  chart,
);
for (const r of results) {
  const [cx, cy] = coords(r);
  const dot = shape(
    "circle",
    {
      cx,
      cy,
      r: 5,
      fill: r.frontier ? "#a9ecc4" : "#90a9bf",
      tabindex: 0,
      role: "button",
      "aria-label": r.name,
    },
    chart,
    r.name +
      " · " +
      r.cost.cell_area +
      " µm² · " +
      r.cost.extracted_delay_ps.toFixed(2) +
      " ps",
  );
  dot.onclick = () => choose(r);
  dot.onkeydown = (e) => {
    if (e.key === "Enter" || e.key === " ") {
      e.preventDefault();
      choose(r);
    }
  };
}

for (const metric of ["cell_area", "extracted_delay_ps"]) {
  const values = results.map((r) => r.cost[metric]);
  for (const v of new Set([Math.min(...values), Math.max(...values)])) {
    const xAxis = metric === "cell_area";
    shape(
      "text",
      {
        x: xAxis ? px(v) : 39,
        y: xAxis ? 126 : py(v) + 3,
        "text-anchor": xAxis ? "middle" : "end",
      },
      chart,
    ).textContent = v.toFixed(2);
  }
}
