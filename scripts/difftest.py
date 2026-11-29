#!/usr/bin/env python3
"""Backend translation validation: differential testing of every LambdaHDL emitter
against the Lean reference semantics (`stepModule`).

For each case written by `lake exe lambda-hdl-difftest` (shipped designs + seeded random
well-formed HModules) this runs

  sv       Verilator on the direct SystemVerilog emitter output (`design.sv`)
  firtool  CIRCT firtool on the FIRRTL emitter output, then Verilator on its SV
  cppsim   the CppSim C++ emitter output (`Sim.hpp`), built with -Wall -Wextra -Werror
  smt2     Z3 on `SMT2.emitTraceEquivCheck` (concrete trace, "outputs differ" => must be unsat)

and compares cycle by cycle with the Lean-computed `expected.txt`, including the cycle at
which an `HAssert` must fire. Emitted SV (direct and firtool) is also linted with
`verilator --lint-only -Wall`; warnings in FATAL_LINT fail the case.

Every (case, backend) yields a set of issue categories. `scripts/difftest_xfail.txt` lists
known failures as `<case> <backend> <cat>[,<cat>...]`:
  * actual == listed           -> XFAIL (ok)
  * actual has a new category  -> FAIL  (new failure; exit 1)
  * actual is a strict subset  -> XPASS (bug fixed: shrink the list; exit 1)
Exit status is 0 only if every result is PASS or XFAIL.

Usage: python3 -I scripts/difftest.py [--n N] [--seed S] [--jobs J] [--only CASE]
       [--no-gen] [--write-xfail FILE] [--backends sv,firtool,cppsim,smt2]
Environment: DIFFTEST_N (random case count, default 40), DIFFTEST_SEED (default 1),
             DIFFTEST_JOBS (default: CPU count).
"""

import argparse
import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT_OUT = os.path.join(ROOT, "gen", "difftest")
DEFAULT_XFAIL = os.path.join(ROOT, "scripts", "difftest_xfail.txt")
BACKENDS = ["sv", "firtool", "cppsim", "smt2"]
TIMEOUT = 300

# Verilator -Wall warnings that signal a (potential) miscompile or illegal construct.
# Style/unused warnings (UNUSEDSIGNAL, DECLFILENAME, ...) are reported only with --verbose.
FATAL_LINT = {
    "WIDTH", "WIDTHEXPAND", "WIDTHTRUNC", "WIDTHCONCAT", "WIDTHXZEXPAND",
    "SELRANGE", "UNDRIVEN", "MULTIDRIVEN", "LATCH", "NOLATCH", "UNOPTFLAT",
    "IMPLICIT", "PINMISSING", "PINNOTFOUND", "CASEINCOMPLETE", "CASEOVERLAP",
    "ALWCOMBORDER",  # CMPCONST is not fatal: it reflects the design (`x <u 0`), not the emitter "BLKANDNBLK", "BLKSEQ", "COMBDLY", "MULTITOP",
    "ASCRANGE", "ENUMVALUE", "INITIALDLY", "ZERODLY", "SIDEEFFECT", "ASSIGNIN",
    "CONTASSREG", "PROCASSWIRE", "WIDTHCONCAT", "SHORTREAL", "REALCVT",
}


def run(cmd, cwd=None, timeout=TIMEOUT, input_text=None):
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout,
                           input=input_text)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return -999, "", f"TIMEOUT after {timeout}s: {' '.join(cmd)}"


def first_lines(text, n=6):
    lines = [l for l in text.strip().splitlines() if l.strip()]
    out = "\n".join("      " + l[:220] for l in lines[:n])
    if len(lines) > n:
        out += f"\n      ... ({len(lines) - n} more lines)"
    return out


# --------------------------------------------------------------------------- testbenches

def vl_ctype_width_ok(w):
    return w <= 64


def gen_verilator_tb(man):
    top = man["top"]
    cls = f"V{top}"
    L = []
    L.append(f'#include "{cls}.h"')
    L.append('#include "verilated.h"')
    L.append("#include <cstdint>\n#include <cstdio>\n#include <cstring>\n#include <fstream>\n"
             "#include <sstream>\n#include <string>\n#include <vector>")
    L.append("""
[[maybe_unused]] static void parse_hex32(const std::string& s, uint32_t* w, int nw) {
  for (int i = 0; i < nw; ++i) w[i] = 0;
  int bit = 0;
  for (int i = (int)s.size() - 1; i >= 0; --i, bit += 4) {
    char c = s[i];
    uint32_t v = (c >= '0' && c <= '9') ? c - '0' : (c >= 'a' && c <= 'f') ? c - 'a' + 10 : c - 'A' + 10;
    if (bit / 32 < nw) w[bit / 32] |= v << (bit % 32);
  }
}
[[maybe_unused]] static uint64_t parse_hex64(const std::string& s) { return std::stoull(s, nullptr, 16); }
[[maybe_unused]] static void print_words(const uint32_t* w, int nw) {
  int i = nw - 1;
  while (i > 0 && w[i] == 0) --i;
  std::printf(" %x", w[i]);
  for (--i; i >= 0; --i) std::printf("%08x", w[i]);
}
""")
    L.append("int main(int argc, char** argv) {")
    L.append("  Verilated::commandArgs(argc, argv);")
    L.append("  VerilatedContext* ctx = new VerilatedContext;")
    L.append("  ctx->fatalOnError(true);")
    L.append(f"  {cls}* top = new {cls}{{ctx}};")
    for d in man["domains"]:
        L.append(f"  top->{d['clk']} = 0;")
        L.append(f"  top->{d['rst']} = {1 if d['active_high'] else 0};")
    for p in man["inputs"]:
        if p["w"] <= 64:
            L.append(f"  top->{p['sv']} = 0;")
        else:
            L.append(f"  for (int i = 0; i < {(p['w'] + 31) // 32}; ++i) top->{p['sv']}[i] = 0;")
    L.append("  top->eval();")
    L.append("  for (int rc = 0; rc < 2; ++rc) {")
    for d in man["domains"]:
        L.append(f"    top->{d['clk']} = 1;")
    L.append("    top->eval();")
    for d in man["domains"]:
        L.append(f"    top->{d['clk']} = 0;")
    L.append("    top->eval();")
    L.append("  }")
    for d in man["domains"]:
        L.append(f"  top->{d['rst']} = {0 if d['active_high'] else 1};")
    L.append("  top->eval();")
    L.append('  std::printf("R\\n"); std::fflush(stdout);')
    L.append('  std::ifstream in(argv[argc - 1]);')
    L.append("  std::string line; int cyc = 0;")
    L.append("  while (std::getline(in, line)) {")
    L.append("    std::istringstream ss(line); std::string tok;")
    for p in man["inputs"]:
        L.append("    ss >> tok;")
        if p["w"] <= 64:
            L.append(f"    top->{p['sv']} = parse_hex64(tok);")
        else:
            nw = (p["w"] + 31) // 32
            L.append(f"    {{ uint32_t w[{nw}]; parse_hex32(tok, w, {nw}); "
                     f"for (int i = 0; i < {nw}; ++i) top->{p['sv']}[i] = w[i]; }}")
    L.append("    top->eval();")
    L.append('    std::printf("C %d", cyc);')
    for p in man["outputs"]:
        if p["w"] <= 64:
            L.append(f'    std::printf(" %llx", (unsigned long long)top->{p["sv"]});')
        else:
            nw = (p["w"] + 31) // 32
            L.append(f"    {{ uint32_t w[{nw}]; for (int i = 0; i < {nw}; ++i) w[i] = top->{p['sv']}[i]; "
                     f"print_words(w, {nw}); }}")
    L.append('    std::printf("\\n"); std::fflush(stdout);')
    for d in man["domains"]:
        L.append(f"    top->{d['clk']} = 1;")
    L.append("    top->eval();")
    L.append("    if (ctx->gotFinish()) { std::printf(\"FINISH %d\\n\", cyc); return 3; }")
    for d in man["domains"]:
        L.append(f"    top->{d['clk']} = 0;")
    L.append("    top->eval();")
    L.append("    ++cyc;")
    L.append("  }")
    L.append("  top->final(); delete top; delete ctx;")
    L.append("  return 0;")
    L.append("}")
    return "\n".join(L) + "\n"


def gen_cppsim_tb(man):
    top = man["top"]
    L = ['#include "Sim.hpp"', "#include <fstream>", "#include <sstream>", "#include <string>",
         "#include <cinttypes>"]
    L.append("""
[[maybe_unused]] static void parse_hex64w(const std::string& s, uint64_t* w, int nw) {
  for (int i = 0; i < nw; ++i) w[i] = 0;
  int bit = 0;
  for (int i = (int)s.size() - 1; i >= 0; --i, bit += 4) {
    char c = s[i];
    uint64_t v = (c >= '0' && c <= '9') ? (uint64_t)(c - '0') : (uint64_t)(c - 'a' + 10);
    if (bit / 64 < nw) w[bit / 64] |= v << (bit % 64);
  }
}
template <size_t W> [[maybe_unused]] static void print_wide(const WideBV<W>& x) {
  int i = (int)WideBV<W>::NW - 1;
  while (i > 0 && x.w[i] == 0) --i;
  std::printf(" %" PRIx64, x.w[i]);
  for (--i; i >= 0; --i) std::printf("%016" PRIx64, x.w[i]);
}
""")
    L.append("int main(int argc, char** argv) {")
    L.append("  (void)argc;")
    L.append(f"  static Sim_{top} s;")
    L.append("  s.reset();")
    L.append('  std::printf("R\\n"); std::fflush(stdout);')
    L.append("  std::ifstream in(argv[1]);")
    L.append("  std::string line; int cyc = 0;")
    L.append("  while (std::getline(in, line)) {")
    L.append("    std::istringstream ss(line); std::string tok;")
    for p in man["inputs"]:
        L.append("    ss >> tok;")
        if p["bit"]:
            L.append(f"    s.{p['cpp']} = std::stoull(tok, nullptr, 16) != 0;")
        elif p["w"] <= 64:
            L.append(f"    s.{p['cpp']} = std::stoull(tok, nullptr, 16);")
        else:
            nw = (p["w"] + 63) // 64
            L.append(f"    parse_hex64w(tok, s.{p['cpp']}.w, {nw});")
    L.append("    s.eval();")
    L.append('    std::printf("C %d", cyc);')
    for p in man["outputs"]:
        if p["bit"]:
            L.append(f'    std::printf(" %x", (unsigned)s.{p["cpp"]});')
        elif p["w"] <= 64:
            L.append(f'    std::printf(" %" PRIx64, (uint64_t)s.{p["cpp"]});')
        else:
            L.append(f"    print_wide(s.{p['cpp']});")
    L.append('    std::printf("\\n"); std::fflush(stdout);')
    L.append("    s.tick();")
    L.append("    ++cyc;")
    L.append("  }")
    L.append("  return 0;")
    L.append("}")
    return "\n".join(L) + "\n"


# --------------------------------------------------------------------------- comparison

class Result:
    def __init__(self, case, backend):
        self.case = case
        self.backend = backend
        self.issues = []  # list of (category, detail)
        self.skipped = None

    def add(self, cat, detail):
        self.issues.append((cat, detail))

    @property
    def cats(self):
        return sorted({c for c, _ in self.issues})


def load_expected(cdir):
    with open(os.path.join(cdir, "expected.txt")) as f:
        return [[int(t, 16) for t in l.split()] for l in f.read().splitlines() if l.strip()]


def compare_trace(res, man, expected, rc, out, err):
    """Compare a testbench run (lines `C <cyc> <hex>...`) with the Lean expectation."""
    names = [o["sv"] for o in man["outputs"]]
    afc = man["assert_fail_cycle"]
    rows = {}
    reset_done = False
    for line in out.splitlines():
        if line == "R":
            reset_done = True
        elif line.startswith("C "):
            toks = line.split()
            rows[int(toks[1])] = toks[2:]
    combined = out + "\n" + err
    stopped = rc != 0
    assert_msg = bool(re.search(r"ASSERT FAIL|Assertion|%Fatal|\$fatal|assert", combined, re.I))
    if rc == -999:
        res.add("runtime", "timeout")
        return
    if not reset_done:
        if stopped and assert_msg:
            res.add("assert", "assertion fired during reset (before cycle 0)\n" + first_lines(combined, 3))
        else:
            res.add("runtime", f"testbench died during reset (rc={rc})\n" + first_lines(combined))
        return
    ncyc = len(rows)
    limit = len(expected) if afc is None else afc + 1
    # Output comparison over the cycles both sides produced.
    mism = []
    for t in range(min(limit, ncyc)):
        got = rows.get(t)
        if got is None or len(got) != len(names):
            res.add("runtime", f"cycle {t}: malformed testbench output line")
            return
        for i, nm in enumerate(names):
            g = int(got[i], 16)
            if g != expected[t][i]:
                mism.append((t, nm, expected[t][i], g))
    if mism:
        t0 = mism[0][0]
        first = [m for m in mism if m[0] == t0]
        lines = [f"first mismatch at cycle {t0} ({len(mism)} mismatching signal-cycles in total):"]
        for (t, nm, e, g) in first[:8]:
            w = next(o["w"] for o in man["outputs"] if o["sv"] == nm)
            lines.append(f"      {nm} (w={w}): expected 0x{e:x}, got 0x{g:x}")
        if len(first) > 8:
            lines.append(f"      ... {len(first) - 8} more signals at cycle {t0}")
        res.add("mismatch", "\n".join(lines))
    # Assertion / termination behaviour.
    if afc is None:
        if stopped:
            if assert_msg:
                res.add("assert", f"spurious assertion failure after cycle {ncyc - 1} (Lean: all asserts hold)\n"
                        + first_lines(combined, 3))
            else:
                res.add("runtime", f"testbench exited rc={rc} after {ncyc} cycles\n" + first_lines(err))
        elif ncyc != len(expected):
            res.add("runtime", f"testbench produced {ncyc} cycles, expected {len(expected)}")
    else:
        names_ = ", ".join(man["assert_fail_names"])
        if not stopped:
            res.add("assert", f"missing assertion failure: Lean says {names_} fails at cycle {afc}, "
                    f"backend ran all {ncyc} cycles")
        elif ncyc - 1 != afc:
            res.add("assert", f"assertion stop after cycle {ncyc - 1}, Lean expects stop after cycle {afc} ({names_})\n"
                    + first_lines(combined, 3))


# --------------------------------------------------------------------------- backends

def lint_sv(res, path, top, verbose):
    rc, out, err = run(["verilator", "--lint-only", "-Wall", "-Wno-fatal", "--top-module", top, path])
    text = out + err
    fatal, other = [], []
    for m in re.finditer(r"%(Warning|Error)-?([A-Z0-9_]*)?: (.*)", text):
        kind, code, msg = m.group(1), m.group(2), m.group(3)
        if kind == "Error" or code in FATAL_LINT:
            fatal.append(f"{kind}-{code}: {msg}")
        else:
            other.append(f"{kind}-{code}: {msg}")
    if rc != 0 and not fatal:
        fatal.append(f"verilator --lint-only rc={rc}: {text.strip()[:300]}")
    if fatal:
        uniq = sorted(set(re.sub(r"\S+\.sv:\d+:\d+:\s*", "", f) for f in fatal))
        res.add("lint", f"verilator -Wall: {len(fatal)} fatal warnings, e.g.:\n" + first_lines("\n".join(uniq), 5))
    if verbose and other:
        print(f"    [{res.case}/{res.backend}] non-fatal lint: {len(other)}")


VL_DEFINES = ["-DVERILATOR=1", "-DVM_COVERAGE=0", "-DVM_SC=0", "-DVM_TIMING=0", "-DVM_TRACE=0",
              "-DVM_TRACE_FST=0", "-DVM_TRACE_VCD=0", "-DVM_TRACE_SAIF=0", "-DVM_VPI=0",
              "-faligned-new", "-fcf-protection=none", "-w", "-O0"]
VLRT = {}


def prepare_verilator_runtime(out_dir):
    """Compile the Verilator runtime once per run (instead of once per model)."""
    rc, root, err = run(["verilator", "-getenv", "VERILATOR_ROOT"])
    root = root.strip()
    inc = os.path.join(root, "include")
    rt = os.path.join(out_dir, "_vlrt")
    os.makedirs(rt, exist_ok=True)
    objs = []
    for src in ["verilated.cpp", "verilated_threads.cpp"]:
        obj = os.path.join(rt, src.replace(".cpp", ".o"))
        rc, out, err = run(["g++", "-std=c++17", "-I", inc, "-I", os.path.join(inc, "vltstd")] + VL_DEFINES
                           + ["-c", os.path.join(inc, src), "-o", obj])
        if rc != 0:
            sys.exit(f"[difftest] failed to build Verilator runtime {src}:\n{err}")
        objs.append(obj)
    VLRT.update(inc=inc, objs=objs)


def verilator_sim(res, cdir, sub, sv_path, man, expected):
    top = man["top"]
    bdir = os.path.join(cdir, f"obj_{sub}")
    shutil.rmtree(bdir, ignore_errors=True)
    os.makedirs(bdir)
    cmd = ["verilator", "--cc", "-Wno-fatal", "-Wno-lint", "-Wno-style",
           "--x-assign", "0", "--x-initial", "0", "--top-module", top, "-Mdir", bdir, sv_path]
    rc, out, err = run(cmd)
    if rc != 0:
        errs = [l for l in (out + err).splitlines() if "%Error" in l or "error:" in l]
        res.add("compile", "Verilator build failed:\n" + first_lines("\n".join(errs) or (out + err)))
        return
    gen_cpps = sorted(f for f in os.listdir(bdir) if f.endswith(".cpp"))
    tb = os.path.join(bdir, "tb_all.cpp")
    with open(tb, "w") as f:
        f.write(gen_verilator_tb(man))
        for c in gen_cpps:
            f.write(f'#include "{c}"\n')
    exe = os.path.join(bdir, "tb")
    rc, out, err = run(["g++", "-std=c++17", "-I", bdir, "-I", VLRT["inc"], "-I",
                        os.path.join(VLRT["inc"], "vltstd")] + VL_DEFINES
                       + [tb] + VLRT["objs"] + ["-pthread", "-latomic", "-o", exe])
    if rc != 0:
        errs = [l for l in err.splitlines() if "error" in l]
        res.add("compile", "C++ build of the Verilator model failed:\n" + first_lines("\n".join(errs) or err))
        return
    rc, out, err = run([exe, os.path.join(cdir, "stim.txt")], timeout=60)
    compare_trace(res, man, expected, rc, out, err)


def backend_sv(cdir, man, expected, verbose):
    res = Result(man["name"], "sv")
    sv = os.path.join(cdir, "design.sv")
    lint_sv(res, sv, man["top"], verbose)
    verilator_sim(res, cdir, "sv", sv, man, expected)
    return res


def backend_firtool(cdir, man, expected, verbose):
    res = Result(man["name"], "firtool")
    fir = os.path.join(cdir, "design.fir")
    sv = os.path.join(cdir, "firtool.sv")
    rc, out, err = run(["firtool", "--format=fir", "--disable-all-randomization", "--strip-debug-info",
                        "--verification-flavor=if-else-fatal",
                        "--lowering-options=disallowLocalVariables,disallowPackedArrays", fir, "-o", sv])
    if rc != 0:
        errs = [l for l in err.splitlines() if "error" in l]
        res.add("firtool", "firtool rejected the FIRRTL:\n" + first_lines("\n".join(errs) or err))
        return res
    lint_sv(res, sv, man["top"], verbose)
    verilator_sim(res, cdir, "firtool", sv, man, expected)
    return res


def backend_cppsim(cdir, man, expected, verbose):
    res = Result(man["name"], "cppsim")
    bdir = os.path.join(cdir, "obj_cppsim")
    os.makedirs(bdir, exist_ok=True)
    tb = os.path.join(bdir, "tb.cpp")
    with open(tb, "w") as f:
        f.write(gen_cppsim_tb(man))
    exe = os.path.join(bdir, "tb")
    base = ["g++", "-std=c++17", "-O1", "-I", cdir, tb, "-o", exe]
    # -Wtautological-compare / -Wtype-limits only reflect the *design* (`x == x`, `x <u 0`),
    # not the emitter.
    rc, out, err = run(base + ["-Wall", "-Wextra", "-Werror", "-Wno-tautological-compare",
                               "-Wno-type-limits"])
    if rc != 0:
        rc2, out2, err2 = run(base + ["-w"])
        if rc2 != 0:
            errs = [l for l in err2.splitlines() if "error" in l]
            res.add("compile", "C++ compile failed:\n" + first_lines("\n".join(errs) or err2))
            return res
        warns = sorted(set(re.sub(r"^.*?:\d+:\d+: ", "", l) for l in err.splitlines()
                           if "error:" in l or "warning:" in l))
        res.add("warning", "-Wall -Wextra -Werror failed:\n" + first_lines("\n".join(warns), 4))
    rc, out, err = run([exe, os.path.join(cdir, "stim.txt")], timeout=60)
    if rc < 0 and rc != -999 and "ASSERT FAIL" not in err:
        res.add("runtime", f"CppSim crashed (signal {-rc})\n" + first_lines(err))
        return res
    compare_trace(res, man, expected, rc, out, err)
    return res


def smt_value(tok):
    if tok == "true":
        return 1
    if tok == "false":
        return 0
    if tok.startswith("#x"):
        return int(tok[2:], 16)
    if tok.startswith("#b"):
        return int(tok[2:], 2)
    m = re.match(r"\(_ bv(\d+) \d+\)", tok)
    if m:
        return int(m.group(1))
    raise ValueError(tok)


def ground_inputs(script):
    """Turn `(declare-const in_tK S)` + `(assert (= in_tK V))` into `(define-fun in_tK () S V)`.

    Equisatisfiable rewrite that makes the whole trace query ground, so z3's simplifier
    evaluates it instead of bit-blasting wide multipliers."""
    vals = {}
    for m in re.finditer(r"^\(assert \(= (\S+) (.*)\)\)$", script, re.M):
        vals[m.group(1)] = m.group(2)

    def decl(m):
        nm, sort = m.group(1), m.group(2)
        return f"(define-fun {nm} () {sort} {vals[nm]})" if nm in vals else m.group(0)
    out = re.sub(r"^\(declare-const (\S+) (.*)\)$", decl, script, flags=re.M)
    return re.sub(r"^\(assert \(= (\S+) (.*)\)\)$",
                  lambda m: "" if m.group(1) in vals else m.group(0), out, flags=re.M)


def backend_smt2(cdir, man, expected, verbose):
    res = Result(man["name"], "smt2")
    if not man["smt2"]:
        res.skipped = "hierarchical design (emitTraceEquivCheck is single-module only)"
        return res
    path = os.path.join(cdir, "trace.smt2")
    with open(path) as f:
        script = ground_inputs(f.read())
    gpath = os.path.join(cdir, "trace_ground.smt2")
    with open(gpath, "w") as f:
        f.write(script)
    rc, out, err = run(["z3", "-T:120", gpath])
    text = (out + err).strip()
    if rc != 0 or "error" in text:
        errs = [l for l in text.splitlines() if "error" in l]
        res.add("z3-error", "z3 rejected the SMT2:\n" + first_lines("\n".join(errs) or text))
        return res
    if text == "unsat":
        return res
    if text != "sat":
        res.add("z3-unknown", f"z3 returned '{text}' (expected unsat)")
        return res
    # sat: ask z3 for the SMT2 model's output values to localize the divergence.
    terms = []
    for t in range(man["cycles"]):
        for i, o in enumerate(man["outputs"]):
            terms.append((t, i, o["smt"].replace("@T@", str(t))))
    probe = script + "\n" + "\n".join(f"(get-value ({tm}))" for (_, _, tm) in terms) + "\n"
    rc, out, err = run(["z3", "-T:120", "-in"], input_text=probe)
    vals = re.findall(r"\(\((.*)\s+(true|false|#x[0-9a-fA-F]+|#b[01]+|\(_ bv\d+ \d+\))\)\)", out)
    mism = []
    if len(vals) == len(terms):
        for (t, i, _), (_, v) in zip(terms, vals):
            g = smt_value(v)
            if g != expected[t][i]:
                mism.append((t, man["outputs"][i]["sv"], expected[t][i], g))
    if mism:
        t0 = mism[0][0]
        lines = [f"z3 sat: SMT2 transition encoding diverges, first at cycle {t0} "
                 f"({len(mism)} mismatching signal-cycles):"]
        for (t, nm, e, g) in [m for m in mism if m[0] == t0][:8]:
            lines.append(f"      {nm}: expected 0x{e:x}, smt2 0x{g:x}")
        res.add("sat", "\n".join(lines))
    else:
        res.add("sat", "z3 sat (outputs differ from Lean) but divergence could not be localized")
    return res


BACKEND_FNS = {"sv": backend_sv, "firtool": backend_firtool, "cppsim": backend_cppsim, "smt2": backend_smt2}


def run_case(cdir, backends, verbose):
    with open(os.path.join(cdir, "manifest.json")) as f:
        man = json.load(f)
    expected = load_expected(cdir)
    results = []
    for b in backends:
        try:
            results.append(BACKEND_FNS[b](cdir, man, expected, verbose))
        except Exception as e:  # never let a driver bug look like a pass
            r = Result(man["name"], b)
            r.add("driver", f"driver exception: {e!r}")
            results.append(r)
    return man, results


# --------------------------------------------------------------------------- xfail

XFAIL_HEADER = """\
# Known failures for `make difftest`:  <case> <backend> <categories>
# Regenerate with `python3 -I scripts/difftest.py --xfail /dev/null --write-xfail FILE`, review
# the diff, and only ever *shrink* this list as emitter fixes land (an entry that now passes is
# reported as XPASS and fails the target until it is removed).
#
# Bug legend (each has a directed single-construct case dir_*):
#   dir_DirVecIdxMod    [known] Verilog non-pow2 dynamic index `((a+b) % n)` evaluated at 32 bits
#   dir_DirNarrowIdx    [known] FIRRTL narrow non-pow2 index: bits(rem(i,..)) high >= width  (+ SV WIDTH lint)
#   dir_DirAssertLowRst [known] FIRRTL assert enable ignores active-low reset (fires in reset / never after)
#   dir_DirRamInit      [known] FIRRTL drops writable-RAM initData
#                       [NEW]   Verilog+FIRRTL: syncBRAM read latch not reset (cycle 0 = mem[addr@reset], Lean 0)
#   dir_DirLutInit      [known] FIRRTL drops writable combLUT initData
#   dir_DirZeroCat      [known] bv 0 concat emitted as 1 bit (SV, FIRRTL, SMT2)
#   dir_DirW1Ext        [known] Verilog 1-bit slice/sext temps (`logic t; t[0:0]`)
#   dir_DirCombChain    [known] stepModule: combLUT address from stale first-pass wires
#                       [NEW]   CppSim reproduces a (different) stale value; SMT2 `unknown constant`
#   dir_DirStrb8        [NEW]   Verilog: 1-bit byte-strobe temp for dataWidth=8 indexed `[0]`
#   dir_DirHugeShr      [NEW]   FIRRTL: dshr by constant >= 2^31 rejected by firtool (not saturated)
#   dir_DirLut          [NEW]   CppSim: unused `_raddr_/_ren_` locals for combLUT (-Werror)
#                       [NEW]   Verilog: dynamic pow2 index narrower/wider than clog2 n (WIDTH lint)
# Random cases list the enabled Profile features (LambdaHDL/DiffTest/Gen.lean); clean-profile
# cases may only carry the CppSim combLUT warning.
"""


def load_xfail(path):
    xf = {}
    if not os.path.exists(path):
        return xf
    with open(path) as f:
        for ln, line in enumerate(f, 1):
            line = line.split("#", 1)[0].strip()
            if not line:
                continue
            parts = line.split()
            if len(parts) != 3:
                sys.exit(f"[difftest] {path}:{ln}: expected '<case> <backend> <cat>[,<cat>]'")
            xf[(parts[0], parts[1])] = sorted(set(parts[2].split(",")))
    return xf


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", default=DEFAULT_OUT)
    ap.add_argument("--n", type=int, default=int(os.environ.get("DIFFTEST_N", "40")))
    ap.add_argument("--seed", type=int, default=int(os.environ.get("DIFFTEST_SEED", "1")))
    ap.add_argument("--jobs", type=int, default=int(os.environ.get("DIFFTEST_JOBS", str(os.cpu_count() or 4))))
    ap.add_argument("--only", action="append", default=[])
    ap.add_argument("--backends", default=",".join(BACKENDS))
    ap.add_argument("--no-gen", action="store_true", help="reuse existing cases in --out")
    ap.add_argument("--xfail", default=DEFAULT_XFAIL)
    ap.add_argument("--write-xfail", metavar="FILE", help="write current failures as an xfail list")
    ap.add_argument("--verbose", "-v", action="store_true")
    args = ap.parse_args()
    backends = [b for b in args.backends.split(",") if b]
    for b in backends:
        if b not in BACKENDS:
            sys.exit(f"[difftest] unknown backend {b}")

    t0 = time.time()
    if not args.no_gen:
        shutil.rmtree(args.out, ignore_errors=True)
        rc, out, err = run(["lake", "exe", "lambda-hdl-difftest", "--out", args.out,
                            "--n", str(args.n), "--seed", str(args.seed)], cwd=ROOT, timeout=1800)
        sys.stdout.write(out)
        if rc != 0:
            sys.stderr.write(err)
            sys.exit(f"[difftest] case generator failed (rc={rc})")
    with open(os.path.join(args.out, "cases.txt")) as f:
        cases = [c for c in f.read().split() if c]
    if args.only:
        cases = [c for c in cases if c in args.only]
    for tool in ["verilator", "firtool", "z3", "g++"]:
        if shutil.which(tool) is None:
            sys.exit(f"[difftest] required tool '{tool}' not found (run inside `nix develop`)")

    prepare_verilator_runtime(args.out)
    xfail = load_xfail(args.xfail)
    print(f"[difftest] {len(cases)} cases x {len(backends)} backends, {args.jobs} jobs")
    all_results = []
    case_features = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
        futs = {ex.submit(run_case, os.path.join(args.out, c), backends, args.verbose): c for c in cases}
        for fut in concurrent.futures.as_completed(futs):
            man, results = fut.result()
            all_results.extend(results)
            if man["kind"] == "random":
                case_features[man["name"]] = man.get("features", [])

    order = {c: i for i, c in enumerate(cases)}
    all_results.sort(key=lambda r: (order[r.case], BACKENDS.index(r.backend)))
    counts = {"PASS": 0, "FAIL": 0, "XFAIL": 0, "XPASS": 0, "SKIP": 0}
    bad = []
    seen_keys = set()
    for r in all_results:
        key = (r.case, r.backend)
        seen_keys.add(key)
        if r.skipped:
            counts["SKIP"] += 1
            if key in xfail:
                bad.append(("XPASS", r, f"listed as {','.join(xfail[key])} but skipped ({r.skipped})"))
                counts["XPASS"] += 1
            continue
        exp = xfail.get(key, [])
        act = r.cats
        if not act and not exp:
            counts["PASS"] += 1
        elif act == exp:
            counts["XFAIL"] += 1
        elif set(act) - set(exp):
            counts["FAIL"] += 1
            bad.append(("FAIL", r, f"new failure categories {sorted(set(act) - set(exp))}"
                        + (f" (xfail lists {','.join(exp)})" if exp else "")))
        else:
            counts["XPASS"] += 1
            bad.append(("XPASS", r, f"xfail lists {','.join(exp)}, now only {act or 'PASS'} -- "
                        f"update {os.path.relpath(args.xfail, ROOT)}"))
    ran_all = not args.only and backends == BACKENDS
    if ran_all:
        for key, cats in sorted(xfail.items()):
            m = re.match(r"rand_(\d+)_(\d+)$", key[0])
            if m and (int(m.group(1)) != args.seed or int(m.group(2)) >= args.n):
                continue  # random case outside this run's seed/count
            if key not in seen_keys:
                counts["XPASS"] += 1
                bad.append(("XPASS", Result(*key), f"stale xfail entry ({','.join(cats)}): case not generated"))

    for kind, r, why in bad:
        print(f"\n[{kind}] {r.case} / {r.backend}: {why}")
        for cat, detail in r.issues:
            print(f"  - {cat}: {detail}")
    if args.verbose:
        for r in all_results:
            if r.issues and (r.case, r.backend) in xfail and r.cats == xfail[(r.case, r.backend)]:
                print(f"\n[XFAIL] {r.case} / {r.backend}")
                for cat, detail in r.issues:
                    print(f"  - {cat}: {detail}")

    if args.write_xfail:
        with open(args.write_xfail, "w") as f:
            f.write(XFAIL_HEADER)
            for r in all_results:
                if r.cats:
                    feats = case_features.get(r.case)
                    note = ("features: " + (",".join(feats) or "none (clean profile)")) if feats is not None \
                        else r.issues[0][1].splitlines()[0][:120]
                    f.write(f"{r.case} {r.backend} {','.join(r.cats)}  # {note}\n")
        print(f"[difftest] wrote {args.write_xfail}")

    dt = time.time() - t0
    summary = ", ".join(f"{v} {k}" for k, v in counts.items())
    print(f"\n[difftest] {summary}  ({dt:.0f}s)")
    if counts["FAIL"] or counts["XPASS"]:
        print("[difftest] FAILED: new emitter/semantics divergence or stale expected-failure entries (see above)")
        sys.exit(1)
    print("[difftest] OK")


if __name__ == "__main__":
    main()
