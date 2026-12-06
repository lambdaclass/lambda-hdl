"""Integration test using the installed CLI and an ORFS Nangate45 platform."""
from pathlib import Path
import json
import re
import subprocess
import sys
import tempfile
from html.parser import HTMLParser


class Links(HTMLParser):
    def __init__(self):
        super().__init__()
        self.paths = []

    def handle_starttag(self, tag, attrs):
        self.paths.extend(value for key, value in attrs if key in ("href", "src") and not value.startswith("https://"))


def check_generated_routes(generated, baseline):
    evidence = json.loads((generated / "proposals.json").read_text())
    assert evidence["contract"] == list(range(4))
    seen = set()
    for key in ("acceptedWirings", "rejectedWirings"):
        for wiring in evidence[key]:
            order = wiring["swap"]
            leaves = tuple(wiring["leaves"])
            assert (order, leaves) not in seen
            seen.add((order, leaves))
            outputs = [leaves[a] for a in ([0, 2, 1, 3] if order else range(4))]
            if key == "acceptedWirings":
                assert outputs == evidence["contract"]
            else:
                i = wiring["selector"]
                assert wiring["actual"] == outputs[i] != evidence["contract"][i] == wiring["expected"]
    assert len(seen) == 512 and len(evidence["acceptedWirings"]) == 2
    measured = json.loads((generated / "route/report.json").read_text())
    assert measured["pins_sha256"] == baseline["pins_sha256"]
    def by_rtl(report):
        return {row["rtl_sha256"]: row["cost"] for row in report["candidates"]}
    assert len(by_rtl(measured)) == 5
    assert by_rtl(measured) == by_rtl(baseline)


def main(platform):
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run(["lambda-hdl", "explore", "examples/explore/Mux.lean", "--enumerate",
                        "--route-nangate45", platform, "--out", tmp], check=True)
        run, = Path(tmp).glob("run-*")
        search = json.loads((run / "search.json").read_text())
        route = run / "route"
        results = json.loads((route / "report.json").read_text())
        rows = results["candidates"]
        assert {r["name"] for r in rows} == {"reference", *search["pareto"]}
        assert len({r["folder"] for r in rows}) == len({r["rtl_sha256"] for r in rows})
        assert all(r["cost"]["extracted_delay_ps"] > 0 for r in rows)
        for folder in {r["folder"] for r in rows}:
            assert (route / folder / "pins.tcl").read_bytes() == (route / "0/pins.tcl").read_bytes()
            assert (route / folder / "routed.spef").stat().st_size > 0
        links = Links()
        page = (route / "index.html").read_text()
        links.feed(page)
        embedded = re.search(r'<script id="data" type="application/json">(.*?)</script>', page, re.S)
        payload = json.loads(embedded[1])
        assert payload["description"] == search["description"]
        assert payload["rejected"] == [a for a in search["attempts"] if a["status"] == "rejected"]
        assert len(payload["rejected"]) == 4
        views = payload["results"]
        assert len(views) == len({r["folder"] for r in rows})
        for view in views:
            assert view["geometry"]["cells"] and view["geometry"]["wires"]
            assert {p[0] for p in view["geometry"]["pins"]} >= {"out", "pins[0]"}
            assert view["geometry"]["wire_um"] > 0 and view["path_nets"]
            assert view["axioms"] is not None
            assert set(view["axioms"]) <= {"propext", "Quot.sound", "Classical.choice"}
            assert view["routing_drc"] == 0
            assert view["start"] and view["end"] and view["path"]
        assert links.paths and all((route / link).is_file() for link in links.paths)
        out = Path(tmp) / "generated"
        subprocess.run(["lambda-hdl", "explore", "examples/explore/Routing.lean",
                        "--route-nangate45", platform, "--out", out], check=True)
        generated, = out.glob("run-*")
        check_generated_routes(generated, results)
        out = Path(tmp) / "comparison"
        subprocess.run(["lambda-hdl", "explore", "examples/explore/Enqueue.lean", "--compare-boolean",
                        "--route-nangate45", platform, "--out", out], check=True)
        compared, = out.glob("run-*")
        budget = json.loads((compared / "comparison.json").read_text())
        assert budget["shannonOrders"] == 24 and budget["maxCandidatesPerPolicy"] == 1
        assert budget["egraphNewCandidates"] == 1
        routed = json.loads((compared / "route/report.json").read_text())
        assert {r["name"] for r in routed["candidates"]} == {
            "reference", *budget["supplied"], budget["shannonCandidate"],
            "egraph-unit"
        }
        assert "../comparison.json" in (compared / "route/index.html").read_text()


if __name__ == "__main__":
    if sys.argv[1:2] == ["--compare"]:
        baseline, generated = map(Path, sys.argv[2:])
        check_generated_routes(generated, json.loads((baseline / "route/report.json").read_text()))
    else:
        main(sys.argv[1])
