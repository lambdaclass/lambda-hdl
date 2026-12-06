"""Stage a static exploration report with its referenced artifacts for GitHub Pages."""
from html.parser import HTMLParser
from pathlib import Path
import shutil
import sys


class ReportLinks(HTMLParser):
    def __init__(self):
        super().__init__()
        self.links = set()

    def handle_starttag(self, tag, attrs):
        self.links.update(value for key, value in attrs if key in ("href", "src") and not value.startswith("https://"))


def stage(run, destination):
    run = run.resolve()
    page = run / "route/index.html"
    parser = ReportLinks()
    parser.feed(page.read_text())
    files = {page, run / "report.json", run / "route/route.tcl"}
    files.update((page.parent / link).resolve() for link in parser.links)
    for source in files:
        target = destination / source.relative_to(run)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
    (destination / "index.html").write_text(
        '<!doctype html><html lang="en"><meta charset="utf-8">'
        '<title>LambdaHDL routed candidates</title><meta http-equiv="refresh" content="0; url=route/">'
        '<a href="route/">Open the routed hardware comparison</a></html>')


if __name__ == "__main__":
    stage(Path(sys.argv[1]), Path(sys.argv[2]))
