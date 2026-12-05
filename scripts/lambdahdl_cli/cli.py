"""Command-line entry point for LambdaHDL design exploration."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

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
    explore = commands.add_parser("explore", help="prove equivalent circuits and compare synthesis costs")
    explore.add_argument("study", type=Path, help="Lean file defining a top-level study")
    explore.add_argument("--out", type=Path, default=Path("gen/explore"), help="parent of fresh run directories")
    explore.add_argument("--liberty", type=Path, help="cell library for pre-layout area and delay")
    explore.add_argument("--route-nangate45", type=Path, metavar="PLATFORM",
                         help="detail-route the reference and synthesis Pareto finalists with OpenROAD")
    provider = explore.add_mutually_exclusive_group()
    provider.add_argument("--egraph", action="store_true", help="discover equivalent Boolean gate networks with LambdaSat")
    provider.add_argument("--ollama", metavar="MODEL", help="ask a running Ollama model for proposals")
    provider.add_argument("--replay", metavar="FILE", type=Path, help="evaluate one JSON configuration per line offline")
    provider.add_argument("--enumerate", action="store_true", help="evaluate every declared configuration in order")
    explore.add_argument("--trials", type=positive, help="maximum proposals (default: 5 live, all offline)")
    explore.add_argument("--ollama-url", metavar="URL", help="Ollama base URL (default: http://localhost:11434)")
    args = parser.parse_args(argv)
    if args.ollama_url and not args.ollama:
        parser.error("--ollama-url requires --ollama")
    searching = args.ollama or args.replay or args.enumerate
    if args.trials and not searching:
        parser.error("--trials requires --ollama, --replay, or --enumerate")
    try:
        if args.route_nangate45:
            args.liberty = platform_liberty(args.route_nangate45, args.liberty)
        subprocess.run(["lake", "build", "LambdaHDL.Explore.EGraph" if args.egraph else "LambdaHDL"], check=True)
        if searching:
            success = search(args.study, args.out, args.liberty, model=args.ollama,
                             endpoint=args.ollama_url or "http://localhost:11434",
                             trials=args.trials, replay=args.replay, exhaustive=args.enumerate, route_platform=args.route_nangate45)
            return 0 if success else 1
        work = run(args.study, args.out, args.liberty, egraph=args.egraph)
        if args.route_nangate45:
            route_finalists(work, json.loads((work / "report.json").read_text()), args.route_nangate45)
        return 0
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as exc:
        print(f"lambda-hdl: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
