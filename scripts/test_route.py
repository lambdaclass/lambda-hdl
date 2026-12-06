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
            assert view["start"] and view["end"] and view["path"]
        assert links.paths and all((route / link).is_file() for link in links.paths)


if __name__ == "__main__":
    main(sys.argv[1])
