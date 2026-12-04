#!/usr/bin/env python3
"""Compatibility entry point for the original exploration script."""
import sys

from lambdahdl_cli.cli import main

if __name__ == "__main__":
    sys.exit(main(["explore", *sys.argv[1:]]))
