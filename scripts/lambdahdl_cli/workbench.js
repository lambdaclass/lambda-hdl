"use strict";
const { results, description, rejected, routing, platform } = JSON.parse(
  document.getElementById("data").textContent,
);
function label(r) {
  return r.name === "reference" ? "Reference" : r.name;
}
function variant(r) {
  return (
    Object.entries(r.settings || {})
      .map(([key, value]) => key + "=" + value)
      .join(" · ") ||
    (r.name === "reference" ? "Baseline RTL" : "Verified alternative")
  );
}
function auditLabel(r) {
  return r.axioms == null ? "Unrecorded" : r.axioms.join(", ") || "Axiom-free";
}
const baseline = results.find((r) => r.name === "reference");
const inspector = layoutInspector();
byId("platform").textContent = platform;
const delta = (a, b) => (b ? (((a - b) / b) * 100).toFixed(1) + "%" : "—");
function choose(r) {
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
    ["Study axioms", auditLabel(r)],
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
  inspector.show(r);
}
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
  const order = el("select");
  order.setAttribute("aria-label", "Filter by selector order");
  for (const text of ["Both orders", "Natural", "Swapped"])
    order.append(el("option", text));
  order.onchange = () => filter.onchange();
  filter.onchange = () => {
    const i = filter.selectedIndex - 1;
    for (const o of select.options) {
      const row = routing.rejectedWirings[Number(o.value)];
      o.hidden =
        (i >= 0 && row.selector !== i) ||
        (order.selectedIndex > 0 && row.swap !== (order.selectedIndex === 2));
    }
    const first = Array.from(select.options).find((o) => !o.hidden);
    if (first) {
      select.value = first.value;
      select.onchange();
    } else witness.textContent = "No failures for this selector.";
  };
  byId("attempts").append(filter, order);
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
    label(r),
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
    el("td", r.routing_seconds ?? "Unrecorded"),
    el("td", r.routing_drc ?? "Unrecorded"),
    el("td", r === baseline ? "Reference" : "Equivalence proof"),
    el("td", auditLabel(r)),
  );
  byId("table").append(tr);
}
byId("path-cells").onchange = inspector.redraw;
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
