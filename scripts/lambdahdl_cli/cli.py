"""Command-line entry point for LambdaHDL design exploration."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from .cockpit import TARGETS, run_ui
from .explore import run
from .search import search
from .route import route_finalists, platform_liberty


def positive(value):
    n = int(value)
    if n <= 0:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return n


def main(argv=None):
    parser = argparse.ArgumentParser(prog="lambda-hdl", description="Explore and verify hardware implementations.")
    commands = parser.add_subparsers(dest="command", required=True)
    ui = commands.add_parser("ui", help="open a local cockpit from existing build and exploration artifacts")
    ui.add_argument("--layout-def", type=Path, help="inspect a routed OpenROAD DEF directly")
    ui.add_argument("--cell-lef", type=Path, help="cell library LEF for physical cell outlines")
    ui.add_argument("--target", help="target label for an imported layout")
    ui.add_argument("--root", type=Path, default=Path.cwd(), help="LambdaHDL project checkout")
    ui.add_argument("--explore-dir", type=Path, help="an exploration run or parent of run directories")
    ui.add_argument("--out", type=Path, help="output HTML (default: build/cockpit/index.html)")
    ui.add_argument("--no-open", action="store_true", help="write the cockpit without launching a browser")
    ui.add_argument("--check", action="append", choices=TARGETS, default=[],
                    help="run and record this make target before opening the cockpit (repeatable)")
    explore = commands.add_parser("explore", help="prove equivalent circuits and compare synthesis costs")
    explore.add_argument("study", type=Path, help="Lean file defining a top-level study")
    explore.add_argument("--out", type=Path, default=Path("gen/explore"), help="parent of fresh run directories")
    explore.add_argument("--liberty", type=Path, help="cell library for pre-layout area and delay")
    explore.add_argument("--route-nangate45", type=Path, metavar="PLATFORM",
                         help="detail-route the reference and synthesis Pareto finalists with OpenROAD")
    provider = explore.add_mutually_exclusive_group()
    provider.add_argument("--compare-boolean", action="store_true", help="compare one supplied circuit, LambdaSat and enumerated Shannon trees under one contract")
    provider.add_argument("--egraph", action="store_true", help="discover equivalent Boolean gate networks with LambdaSat")
    provider.add_argument("--ollama", metavar="MODEL", help="ask a running Ollama model for proposals")
    provider.add_argument("--replay", metavar="FILE", type=Path, help="evaluate one JSON configuration per line offline")
    provider.add_argument("--enumerate", action="store_true", help="evaluate every declared configuration in order")
    explore.add_argument("--trials", type=positive, help="maximum proposals (default: 5 live, all offline)")
    explore.add_argument("--ollama-url", metavar="URL", help="Ollama base URL (default: http://localhost:11434)")
    args = parser.parse_args(argv)
    if args.command == "ui":
        if (args.cell_lef or args.target) and not args.layout_def:
            parser.error("--cell-lef and --target require --layout-def")
        if args.layout_def and (args.explore_dir or args.check):
            parser.error("--layout-def is a standalone inspector")
        try:
            return run_ui(args)
        except (OSError, ValueError) as exc:
            print(f"lambda-hdl ui: {exc}", file=sys.stderr)
            return 1
    if args.ollama_url and not args.ollama:
        parser.error("--ollama-url requires --ollama")
    searching = args.ollama or args.replay or args.enumerate
    if args.trials and not searching:
        parser.error("--trials requires --ollama, --replay, or --enumerate")
    try:
        if args.route_nangate45:
            args.liberty = platform_liberty(args.route_nangate45, args.liberty)
        subprocess.run(["lake", "build", "LambdaHDL.Explore.EGraph" if args.egraph or args.compare_boolean else "LambdaHDL"], check=True)
        if searching:
            success = search(args.study, args.out, args.liberty, model=args.ollama,
                             endpoint=args.ollama_url or "http://localhost:11434",
                             trials=args.trials, replay=args.replay, exhaustive=args.enumerate, route_platform=args.route_nangate45)
            return 0 if success else 1
        work = run(args.study, args.out, args.liberty, egraph=args.egraph, compare=args.compare_boolean)
        if args.route_nangate45:
            route_finalists(work, json.loads((work / "report.json").read_text()), args.route_nangate45, route_all=args.compare_boolean)
        return 0
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as exc:
        print(f"lambda-hdl: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
