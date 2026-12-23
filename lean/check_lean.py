#!/usr/bin/env python3
"""Standalone audit and 4-kernel replay verifier for the StronglyPolySFM Lean 4 formalization.

Checks source hygiene (zero `sorry`, `admit`, custom `axiom`, `native_decide`, `sorryAx`,
`unsafe`, `implemented_by`, `extern`, `partial`, `opaque`, or linter disables), pure SpecGate
import firewall, exact character-for-character `*_rfl` proposition readbacks, runs
`lake --wfail build StronglyPolySFM`, verifies `#print axioms` strictly ⊆
{propext, Classical.choice, Quot.sound} for all 75 exported MainTheorem targets, checks
`Lean.isNoncomputable == false` and runs concrete `#eval` tests on all 18 executable solvers,
exports the closed proof terms via `leanexport`, audits the NDJSON export closure, and replays
it independently through `leanchecker`, `leanchecker-paranoid`, and stock Rust `nanoda_bin`.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
MAIN_MODULE = "StronglyPolySFM.MainTheorem"
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"

HEADLINE_NAMES = (
    # Part 1: Submodular Foundations, Ring Family, Edmonds Base Polyhedron & Block Reduction
    "minimizersRingFamily",
    "edmondsGreedyBase",
    "blockFnReduction",
    # Part 2: Section 2 — One-Round Circuit, Endpoint-Lowered Greedy & Prefix Cuts
    "lemGreedy",
    "zeroExcessOptimal",
    "unroundedCutSumByParts",
    "lemCut",
    "exDirCut",
    # Part 3: Section 3 — Local Metric, Hybrid Barrier & Agreement Merging
    "metricCubeAndDualBound",
    "cubeZeroCertified",
    "lemHessianProjAndDerivs",
    "lemHessianSandwichAndMin",
    "lemOuterDikin",
    "lemMergeSoundAndPass",
    # Part 4: Section 4 — Deterministic Coordinate Separation
    "sepParametersBounds",
    "weightedJoinRule",
    "sweepIntervalExact",
    "propSep",
    # Part 5: Section 5 — Barrier Potential Progress
    "elementaryLogExpBounds",
    "lemOffset",
    "lemOldBar",
    "lemNewRow",
    "propProgressAndRationalScore",
    # Part 6: Section 6 — Rational Recentering via Bounded-Step Descent
    "lemSublevel",
    "propRecenter",
    # Part 7: Section 7 & Theorem 1 — Termination, Birkhoff Decoding & End-to-End SFM
    "amgmOriginBarrier",
    "thmRoundsBound",
    "propDecode",
    "thmMain",
    # Part 8: Sections 8–10 — Joint Clearing, Bit-Lengths, Shortcuts, Harvey Lower Bound & Constants
    "jointRowSlackClearing",
    "section9NewtonClearing",
    "arithmeticEnvelopes",
    "lemCertGapAndShortcut",
    "propHarveyLowerBound",
    "verifyPyConstants",
    # Part 9: Computable Executable Solver Soundness & Exactness
    "computableCoreSolversSound",
    "computableTerminalBirkhoffSound",
)

EXPORT_TARGETS: tuple[str, ...] = tuple(
    [f"{MAIN_MODULE}.{name}" for name in HEADLINE_NAMES]
    + [f"{MAIN_MODULE}.{name}_rfl" for name in HEADLINE_NAMES]
    + [f"{MAIN_MODULE}.verified_bundle"]
)

COMPUTABLE_SOLVERS: tuple[str, ...] = (
    "StronglyPolySFM.satisfiesBirkhoffBool",
    "StronglyPolySFM.SpecDefs.isSubmodularComp",
    "StronglyPolySFM.SpecDefs.minValComp",
    "StronglyPolySFM.SpecDefs.minimizersComp",
    "StronglyPolySFM.SpecDefs.pow2AtLeastComp",
    "StronglyPolySFM.SpecDefs.floorRatioComp",
    "StronglyPolySFM.SpecDefs.gaussJordanInvComp",
    "StronglyPolySFM.SpecDefs.metricComp",
    "StronglyPolySFM.SpecDefs.mergeBlocksComp",
    "StronglyPolySFM.SpecDefs.sweepIntervalQ",
    "StronglyPolySFM.SpecDefs.joinSweepComp",
    "StronglyPolySFM.SpecDefs.separateCoordsComp",
    "StronglyPolySFM.SpecDefs.roundedRowComp",
    "StronglyPolySFM.SpecDefs.regularOffsetComp",
    "StronglyPolySFM.SpecDefs.descentStepComp",
    "StronglyPolySFM.SpecDefs.terminalDecodeComp",
    "StronglyPolySFM.SpecDefs.terminalBirkhoffComp",
    "StronglyPolySFM.SpecDefs.sfmSolveComp",
)

AXIOM_CHECK_TARGETS = EXPORT_TARGETS

FORBIDDEN_PATTERN = re.compile(
    r"(?m)^[ \t]*(?:(?:public|private|protected)\s+)?axioms\b"
    r"|\b(?:sorry|admit|native_decide|sorryAx|unsafe|axiom|implemented_by|extern|partial|opaque)\b"
    r"|\bset_option\s+linter\s*\."
)
AXIOM_BLOCK_RE = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.S)
NO_AXIOM_BLOCK_RE = re.compile(r"'([^']+)' does not depend on any axioms")
SOURCE_IMPORT = re.compile(r"^(?:public\s+)?import\s+([\w.]+)", re.M)
DECL = re.compile(r"^(?:theorem|lemma)\s+([\w]+(?:\.\w+)*)(?:\.\{[^}]*\})?", re.M)
NAMESPACE_LINE = re.compile(r"^(namespace|end)\s+([\w.]+)")


def build_base_env() -> dict[str, str]:
    env = dict(os.environ)
    elan_home = Path(env.get("ELAN_HOME") or (Path.home() / ".elan"))
    elan_bin = elan_home / "bin"
    if elan_bin.is_dir():
        env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}"
    return env


def resolve_lake_binaries(root: Path, env: dict[str, str]) -> dict[str, Path]:
    names = ("lake", "lean", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin")
    bins: dict[str, Path] = {}
    lake_path = shutil.which("lake", path=env.get("PATH", ""))
    if lake_path is None:
        raise FileNotFoundError("Could not locate `lake` on PATH or under ELAN_HOME/bin")
    bins["lake"] = Path(lake_path)
    probe = " ; ".join(f"command -v {name} || true" for name in names[1:])
    proc = subprocess.run(
        [str(bins["lake"]), "env", "sh", "-c", probe],
        cwd=root,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=True,
    )
    resolved = [Path(line.strip()) for line in proc.stdout.splitlines() if line.strip()]
    by_name = {p.name: p for p in resolved}
    for name in names[1:]:
        if name in by_name:
            bins[name] = by_name[name]
    return bins


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise RuntimeError(msg)


def lean_code(src: str, name: str) -> str:
    """Elide nested comments and strings, retaining positions and newlines."""
    buf = list(src)
    closing = dict(zip("([{⟨", ")]}⟩"))
    stack = []
    i = depth = 0
    while i < len(src):
        c = src[i]
        if src.startswith("/-", i):
            depth += 1
            buf[i:i+2] = "  "
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            buf[i:i+2] = "  "
            i += 2
        elif depth:
            if c != "\n":
                buf[i] = " "
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = len(src) if j < 0 else j
            buf[i:j] = " " * (j - i)
            i = j
        elif c == '"':
            j = i + 1
            while j < len(src) and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            require(j < len(src), f"{name}: unterminated string")
            buf[i:j+1] = ["\n" if ch == "\n" else " " for ch in src[i:j+1]]
            i = j + 1
        else:
            if c in closing:
                stack.append((closing[c], i))
            elif c in closing.values():
                if not stack or stack.pop()[0] != c:
                    raise RuntimeError(f"{name}:{src.count(chr(10), 0, i)+1}: unexpected {c}")
            i += 1
    require(not depth, f"{name}: unterminated block comment")
    require(not stack, f"{name}: unclosed delimiters {stack[-3:]}")
    return "".join(buf)


def qualified_declarations(source: str):
    stack = []
    for line in source.splitlines():
        scope = NAMESPACE_LINE.match(line)
        if scope:
            if scope[1] == "namespace":
                stack.append(scope[2])
            elif stack and scope[2] == stack[-1]:
                stack.pop()
        decl = DECL.match(line)
        if decl:
            yield ".".join([*stack, decl[1]])


def check_exports(sources: dict[str, str]) -> None:
    main = sources[MAIN_MODULE]
    spec = sources["StronglyPolySFM.SpecGate"]
    decls = list(DECL.finditer(main))
    chunks = {
        m[1]: main[m.start():(decls[i+1].start() if i+1 < len(decls) else len(main))]
        for i, m in enumerate(decls)
    }
    require(len(chunks) == len(decls), "Duplicate main declaration")
    require(len(set(EXPORT_TARGETS)) == len(EXPORT_TARGETS), "Duplicate export target")
    expected = {x.split(".")[-1] for x in EXPORT_TARGETS if x.startswith(MAIN_MODULE + ".")}
    require(expected == set(chunks), f"Main registration mismatch: {expected ^ chunks.keys()}")

    bundle = chunks["verified_bundle"]
    require(re.match(r"theorem\s+verified_bundle\s*:\s*StronglyPolySFM\.SpecGate\.", bundle),
            "Unexpected bundle signature")
    bundle_types = []
    bundle_proofs = []
    for name in HEADLINE_NAMES:
        require(name in chunks, f"Missing theorem: {name}")
        require(name + "_rfl" in chunks, f"Missing rfl gate: {name}")
        decl = chunks[name]
        m = re.match(r"theorem\s+\w+\s*:\s*StronglyPolySFM\.SpecGate\.(\w+)\s*:=", decl)
        require(m is not None, f"Unexpected premise or signature on {name}")
        statement = m[1]
        require(re.search(rf"^def {statement}\s*:\s*Prop\s*:=", spec, re.M),
                f"Missing statement in SpecGate: {statement}")
        bundle_types.append("StronglyPolySFM.SpecGate." + statement)
        bundle_proofs.append(name)

        gate = chunks[name + "_rfl"]
        require(re.search(r":=\s*rfl\s*$", gate), f"Non-reflexive gate: {name}_rfl")
        require(re.match(rf"theorem\s+{name}_rfl\s*:\s*StronglyPolySFM\.SpecGate\.{statement}\s*=", gate),
                f"Expected proposition readback: {name}_rfl")
        body = spec.split(f"def {statement} : Prop :=", 1)[1].strip().split("\n\n", 1)[0].strip()
        rhs = gate.split("=", 1)[1].rsplit(":=", 1)[0].strip()
        require(" ".join(rhs.split()) == "(" + " ".join(body.split()) + ")",
                f"Readback mismatch on {name}_rfl")

    expected_bundle = (
        "theorem verified_bundle : " + " ∧ ".join(bundle_types)
        + " := ⟨" + ", ".join(bundle_proofs) + "⟩ end StronglyPolySFM.MainTheorem"
    )
    require(" ".join(bundle.split()) == expected_bundle,
            "verified_bundle type or proof differs from the closed SpecGate theorems")

    # Pure specification firewall: Defs, SpecDefs, and SpecGate NEVER import proof modules!
    pure_specs = {"StronglyPolySFM.Defs", "StronglyPolySFM.SpecDefs", "StronglyPolySFM.SpecGate"}
    for m in pure_specs:
        for imp in SOURCE_IMPORT.findall(sources[m]):
            require(imp.startswith("Mathlib.") or imp in pure_specs,
                    f"Proof module import `{imp}` forbidden inside pure spec module `{m}`")

    # Module DAG & reachability audit
    visited, visiting = set(), set()

    def visit(module: str) -> None:
        if module in visited:
            return
        require(module not in visiting, f"Import cycle: {module}")
        require(module in sources, f"Unknown project module: {module}")
        visiting.add(module)
        for dep in SOURCE_IMPORT.findall(sources[module]):
            if dep.split(".")[0] == "StronglyPolySFM":
                visit(dep)
        visiting.remove(module)
        visited.add(module)

    visit("StronglyPolySFM")
    require(MAIN_MODULE in visited, "Unreachable MainTheorem")
    require(set(sources) == visited, f"Unreachable files: {sources.keys() - visited}")
    available = {name for module in visited for name in qualified_declarations(sources[module])}
    for name in EXPORT_TARGETS:
        require(name in available, f"Missing declaration: {name}")


def scan_sources(root: Path) -> tuple[int, int]:
    sources: dict[str, str] = {}
    total_lines = 0
    hits: list[str] = []
    for path in [root / "StronglyPolySFM.lean", *sorted((root / "StronglyPolySFM").rglob("*.lean"))]:
        rel = path.relative_to(root)
        source = path.read_text(encoding="utf-8")
        total_lines += len(source.splitlines())
        code = lean_code(source, str(rel))
        sources[".".join(rel.with_suffix("").parts)] = code
        for match in FORBIDDEN_PATTERN.finditer(code):
            line = code.count("\n", 0, match.start()) + 1
            hits.append(f"{rel}:{line}: {match.group()}")
    if hits:
        raise RuntimeError(f"Forbidden Lean constructs ({len(hits)} hits):\n" + "\n".join(hits[:20]))
    lakefile = (root / "lakefile.toml").read_text(encoding="utf-8")
    require((root / "lean-toolchain").read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.35.0",
            "Lean toolchain pin mismatch")
    require("StronglyPolySFM" in set(re.findall(r'\[\[lean_lib\]\]\s*name\s*=\s*"([^"]+)"', lakefile)),
            "Missing StronglyPolySFM lean_lib")
    require(f'rev = "{PIN}"' in lakefile, "Mathlib lakefile pin mismatch")
    manifest_path = root / "lake-manifest.json"
    if manifest_path.exists():
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        require([p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"] == [PIN],
                "Mathlib manifest pin mismatch")
    check_exports(sources)
    return len(sources), total_lines


def source_digest(root: Path) -> str:
    files = ["lakefile.toml", "lean-toolchain", "StronglyPolySFM.lean"]
    if (root / "lake-manifest.json").exists():
        files.append("lake-manifest.json")
    files += sorted(p.relative_to(root).as_posix() for p in (root / "StronglyPolySFM").rglob("*.lean"))
    h = hashlib.sha256()
    for path in files:
        h.update(path.encode() + bytes(1))
        h.update(hashlib.sha256((root / path).read_bytes()).digest())
    return h.hexdigest()


def run_checked(cmd: list[str], root: Path, env: dict[str, str], label: str) -> str:
    proc = subprocess.run(
        cmd,
        cwd=root,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0:
        tail = proc.stdout[-4000:] if proc.stdout else "(no output)"
        raise RuntimeError(f"{label} failed with exit code {proc.returncode}:\n{tail}")
    return proc.stdout


def check_computability_and_eval(root: Path, env: dict[str, str], lake_bin: Path) -> str:
    """Verify via Lean's own environment API that every executable solver is genuinely computable
    (`Lean.isNoncomputable env decl == false`) and run concrete `#eval` smoke tests."""
    checks = "\n".join(
        f'  let ok := !(Lean.isNoncomputable env `{name})\n'
        f'  if !ok then throwError "NONCOMPUTABLE_SOLVER: {name}"'
        for name in COMPUTABLE_SOLVERS
    )
    snippet = (
        "import StronglyPolySFM\n"
        "import Lean\n"
        "open Lean StronglyPolySFM StronglyPolySFM.SpecDefs in\n"
        "run_meta do\n"
        "  let env ← getEnv\n"
        f"{checks}\n"
        '  IO.println "COMPUTABILITY_OK"\n'
        '#eval ("1_isSubmodularComp", StronglyPolySFM.SpecDefs.isSubmodularComp StronglyPolySFM.dirCut3Q, StronglyPolySFM.SpecDefs.isSubmodularComp StronglyPolySFM.endpointRestore3Q, StronglyPolySFM.SpecDefs.isSubmodularComp StronglyPolySFM.diamondCut3Q)\n'
        '#eval ("2_minValComp", StronglyPolySFM.SpecDefs.minValComp StronglyPolySFM.dirCut3Q, StronglyPolySFM.SpecDefs.minValComp StronglyPolySFM.endpointRestore3Q, StronglyPolySFM.SpecDefs.minValComp StronglyPolySFM.diamondCut3Q)\n'
        '#eval ("3_pow2AtLeastComp_floorRatioComp", StronglyPolySFM.SpecDefs.pow2AtLeastComp (1000 / 3 : ℚ), StronglyPolySFM.SpecDefs.floorRatioComp 5 17 64)\n'
        '#eval ("4_gaussJordanInvComp_2I", (StronglyPolySFM.SpecDefs.gaussJordanInvComp [[2, 0], [0, 2]]).map Prod.snd)\n'
        '#eval ("5_joinSweepComp_cancel", let (v, ch) := StronglyPolySFM.SpecDefs.joinSweepComp [1, 0] [-2, 0] [((0, 1), 1)] []; (v[0]? != v[1]?, decide ((ch.map Prod.snd).foldl (· + ·) 0 ≤ 16)))\n'
        '#eval ("6_terminalBirkhoffComp_dirCut3Q", let B := StronglyPolySFM.SpecDefs.terminalBirkhoffComp (by decide : 1 ≤ 3) (StronglyPolySFM.singletonPartition 3) (fun S => StronglyPolySFM.dirCut3Q (S.image (fun i => match i.val with | 0 => 1 | 1 => 0 | _ => 2))); let mins := Finset.univ.filter (fun S => StronglyPolySFM.satisfiesBirkhoffBool B S = true); mins.card)\n'
        '#eval ("7_sfmSolveComp_endpointRestore3Q", match StronglyPolySFM.SpecDefs.sfmSolveComp StronglyPolySFM.endpointRestore3Q 8 32 with | none => (false, (0 : ℚ), 0) | some res => let ok := decide (∀ S : Finset (Fin 3), StronglyPolySFM.satisfiesBirkhoffBool res.birkhoff S = decide (S ∈ StronglyPolySFM.SpecDefs.minimizersComp StronglyPolySFM.endpointRestore3Q)); (ok, res.minValue, (Finset.univ.filter (fun S => StronglyPolySFM.satisfiesBirkhoffBool res.birkhoff S)).card))\n'
        '#eval ("8_sfmSolveComp_dirCut2_rev", let f := fun S : Finset (Fin 2) => if (1 : Fin 2) ∈ S ∧ (0 : Fin 2) ∉ S then (1024 : ℚ) else 0; match StronglyPolySFM.SpecDefs.sfmSolveComp f 8 32 with | none => (false, (0 : ℚ), 0) | some res => let ok := decide (∀ S : Finset (Fin 2), StronglyPolySFM.satisfiesBirkhoffBool res.birkhoff S = decide (S ∈ StronglyPolySFM.SpecDefs.minimizersComp f)); (ok, res.minValue, (Finset.univ.filter (fun S => StronglyPolySFM.satisfiesBirkhoffBool res.birkhoff S)).card))\n'
        '#eval ("9_cut_offset_descent_dirCut2", match StronglyPolySFM.SpecDefs.metricComp (StronglyPolySFM.SpecDefs.cubeRowsQ 2) [0, 0] with | none => (false, false) | some M => match StronglyPolySFM.SpecDefs.roundedRowComp 2 [0, 1] [0, 1024, 0] (1 / 4) with | none => (false, false) | some b => let rho := StronglyPolySFM.SpecDefs.regularOffsetComp M b (1 / 4); let rows := M.rows ++ [(b, rho)]; let N := StronglyPolySFM.SpecDefs.centerGridComp rows; match StronglyPolySFM.SpecDefs.metricComp rows M.z with | none => (false, false) | some M0 => match StronglyPolySFM.SpecDefs.descentStepComp M0 N with | none => (false, false) | some M1 => (decide (0 < rho), decide (M1.score < M0.score)))\n'
    )
    proc = subprocess.run(
        [str(lake_bin), "env", "lean", "--stdin"],
        cwd=root,
        env=env,
        input=snippet,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0 or "COMPUTABILITY_OK" not in proc.stdout:
        raise RuntimeError(f"Computability / #eval check failed:\n{proc.stdout}")
    expected_smoke = (
        '("1_isSubmodularComp", true, true, true)',
        '("2_minValComp", 0, 0, -1)',
        '("3_pow2AtLeastComp_floorRatioComp", 512, 18)',
        '("4_gaussJordanInvComp_2I", some 4)',
        '("5_joinSweepComp_cancel", true, true)',
        '("6_terminalBirkhoffComp_dirCut3Q", 6)',
        '("7_sfmSolveComp_endpointRestore3Q", true, 0, 2)',
        '("8_sfmSolveComp_dirCut2_rev", true, 0, 3)',
        '("9_cut_offset_descent_dirCut2", true, true)',
    )
    for expected in expected_smoke:
        if expected not in proc.stdout:
            raise RuntimeError(f"Smoke test assertion failed (missing {expected!r}):\n{proc.stdout}")
    return proc.stdout.strip()


def check_print_axioms(root: Path, env: dict[str, str], lake_bin: Path) -> tuple[dict[str, list[str]], str]:
    snippet_lines = ["import StronglyPolySFM"]
    for target in AXIOM_CHECK_TARGETS:
        snippet_lines.append(f"#print axioms {target}")
    proc = subprocess.run(
        [str(lake_bin), "env", "lean", "--stdin"],
        cwd=root,
        env=env,
        input="\n".join(snippet_lines) + "\n",
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"`#print axioms` failed:\n{proc.stdout}")
    reported: dict[str, list[str]] = {}
    for m in AXIOM_BLOCK_RE.finditer(proc.stdout):
        name, raw_ax = m.group(1), m.group(2).strip()
        reported[name] = [part.strip() for part in raw_ax.split(",") if part.strip()]
    for m0 in NO_AXIOM_BLOCK_RE.finditer(proc.stdout):
        reported[m0.group(1)] = []
    missing = [t for t in AXIOM_CHECK_TARGETS if t not in reported]
    if missing:
        raise RuntimeError(f"Missing `#print axioms` output for: {missing}\n{proc.stdout}")
    for name, axioms in reported.items():
        extra = set(axioms) - ALLOWED_AXIOMS
        if extra:
            raise RuntimeError(f"Unpermitted axioms for {name}: {sorted(extra)}")
    return reported, proc.stdout


def audit_ndjson_export(export_path: Path, expected_thms: tuple[str, ...]) -> dict[str, object]:
    names: dict[int, str] = {0: ""}
    axioms: set[str] = set()
    found_thms: set[str] = set()
    decl_counts: dict[str, int] = {}
    digest = hashlib.sha256()

    with export_path.open("rb") as stream:
        header = stream.readline()
        if not header:
            raise RuntimeError("Empty leanexport output")
        digest.update(header)
        meta = json.loads(header)["meta"]
        line_count = 1
        for raw_line in stream:
            line_count += 1
            digest.update(raw_line)
            if raw_line.startswith(b'{"in":'):
                record = json.loads(raw_line)
                part = record.get("str") or record["num"]
                atom = part["str"] if "str" in part else str(part["i"] if "i" in part else part.get("num"))
                prefix = names[part["pre"]]
                names[record["in"]] = f"{prefix}.{atom}" if prefix else atom
                continue
            record = json.loads(raw_line)
            if "axiom" in record:
                ax_name = names[record["axiom"]["name"]]
                if ax_name not in ALLOWED_AXIOMS:
                    raise RuntimeError(f"Unpermitted axiom in NDJSON export: {ax_name}")
                axioms.add(ax_name)
                decl_counts["axiom"] = decl_counts.get("axiom", 0) + 1
            elif "thm" in record:
                thm = record["thm"]
                thm_name = names[thm["name"]]
                if thm_name in expected_thms:
                    if "type" not in thm or "value" not in thm:
                        raise RuntimeError(f"Exported theorem {thm_name} missing type or proof term")
                    found_thms.add(thm_name)
                decl_counts["thm"] = decl_counts.get("thm", 0) + 1
            else:
                for key in ("def", "opaque", "inductive", "ctor", "rec", "quot"):
                    if key in record:
                        decl_counts[key] = decl_counts.get(key, 0) + 1
                        break

    missing = set(expected_thms) - found_thms
    if missing:
        raise RuntimeError(f"Missing target theorems in NDJSON export: {sorted(missing)}")

    return {
        "lean_githash": meta["lean"]["githash"],
        "lean_version": meta["lean"].get("version"),
        "bytes": export_path.stat().st_size,
        "lines": line_count,
        "sha256": digest.hexdigest(),
        "axioms": sorted(axioms),
        "targets": sorted(found_thms),
        "decl_counts": decl_counts,
        "total_exported_decls": sum(decl_counts.values()),
    }


def write_gzip_archive(src: Path, dest: Path) -> str:
    dest.parent.mkdir(parents=True, exist_ok=True)
    h = hashlib.sha256()
    with src.open("rb") as inp, dest.open("wb") as out:
        with gzip.GzipFile(filename="", mode="wb", fileobj=out, mtime=0, compresslevel=5) as gz:
            while chunk := inp.read(1 << 20):
                gz.write(chunk)
    with dest.open("rb") as out:
        while chunk := out.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static-only", action="store_true",
                        help="Check source, pins, imports and exports without invoking Lean binaries")
    parser.add_argument("--skip-build", action="store_true")
    parser.add_argument("--fresh", action="store_true")
    parser.add_argument("--allow-missing-nanoda", action="store_true")
    parser.add_argument("--threads", type=int, default=8)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--json-out", type=Path)
    parser.add_argument("--report-out", type=Path)
    return parser.parse_args()


def main() -> int:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    args = parse_args()
    root = Path(__file__).resolve().parent
    t0 = time.monotonic()
    log_lines: list[str] = []

    def emit(msg: str) -> None:
        print(msg, flush=True)
        log_lines.append(msg)

    digest = source_digest(root)
    file_count, total_lines = scan_sources(root)
    emit(f"[1/6] Source audit OK: {file_count} files, {total_lines} lines, 0 forbidden constructs, "
         f"{len(HEADLINE_NAMES)} closed SpecGate theorems + {len(HEADLINE_NAMES)} rfl readbacks + verified_bundle")
    emit(f"Source SHA-256: {digest}")

    if args.static_only:
        emit(f"STATIC ONLY: {len(EXPORT_TARGETS)} registered targets. No elaboration or kernel replay.")
        if args.json_out:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(json.dumps(dict(
                mode="static-only", source_sha256=digest, file_count=file_count,
                total_lines=total_lines, targets=EXPORT_TARGETS
            ), indent=2) + "\n", encoding="utf-8")
        if args.report_out:
            args.report_out.parent.mkdir(parents=True, exist_ok=True)
            args.report_out.write_text("\n".join(log_lines) + "\n", encoding="utf-8")
        return 0

    if sys.platform == "darwin":
        raise RuntimeError("Run the build and proof replay on the remote Colab node. Use --static-only locally.")

    env = build_base_env()
    bins = resolve_lake_binaries(root, env)
    for required in ("lean", "leanexport", "leanchecker", "leanchecker-paranoid"):
        if required not in bins:
            raise FileNotFoundError(f"Required Lean binary `{required}` not found in `lake env`")

    if args.skip_build:
        emit("[2/6] Build skipped (--skip-build)")
    else:
        run_checked([str(bins["lake"]), "--wfail", "build", "StronglyPolySFM"], root, env, "lake --wfail build")
        emit("[2/6] K1 `lake --wfail build StronglyPolySFM` exited 0 (0 errors, 0 warnings)")

    axioms_map, raw_axioms = check_print_axioms(root, env, bins["lake"])
    emit(f"[3/6] `#print axioms` OK across ALL {len(AXIOM_CHECK_TARGETS)} targets (strictly ⊆ [Classical.choice, Quot.sound, propext]):")
    for name in AXIOM_CHECK_TARGETS:
        emit(f"      - {name}: {axioms_map[name]}")

    comp_out = check_computability_and_eval(root, env, bins["lake"])
    emit(f"      Computability (`Lean.isNoncomputable == false` on {len(COMPUTABLE_SOLVERS)} solvers) + concrete `#eval` OK:")
    for line in comp_out.splitlines():
        emit(f"        {line}")

    report: dict[str, object] = {
        "file_count": file_count,
        "source_sha256": digest,
        "headline_gate_count": len(HEADLINE_NAMES),
        "targets": EXPORT_TARGETS,
        "computable_solvers": COMPUTABLE_SOLVERS,
        "computability_and_eval": comp_out,
        "build_ran": not args.skip_build,
        "total_lines": total_lines,
        "axioms": axioms_map,
        "raw_print_axioms": raw_axioms.strip(),
    }

    with tempfile.TemporaryDirectory(prefix="strongly-poly-sfm-lean-") as tmp:
        workdir = Path(tmp)
        ndjson_path = workdir / "strongly_poly_sfm_export.ndjson"
        with ndjson_path.open("wb") as out:
            subprocess.run(
                [str(bins["lake"]), "env", str(bins["leanexport"]), MAIN_MODULE, "--", *EXPORT_TARGETS],
                cwd=root,
                env=env,
                stdout=out,
                check=True,
            )
        summary = audit_ndjson_export(ndjson_path, EXPORT_TARGETS)
        report["export"] = summary
        emit(
            "[4/6] `leanexport` OK: "
            f"{summary['bytes']} bytes, {summary['lines']} lines, "
            f"{summary['total_exported_decls']} declarations, "
            f"axioms={summary['axioms']}, sha256={summary['sha256']}"
        )

        lc_out = run_checked(
            [str(bins["leanchecker"]), "--from-export", str(ndjson_path)],
            root,
            env,
            "leanchecker --from-export",
        )
        lc_line = lc_out.strip().splitlines()[-1] if lc_out.strip() else "exit 0"
        emit(f"[5/6] K2 `leanchecker --from-export`: {lc_line}")
        report["leanchecker_from_export"] = lc_line

        lcp_out = run_checked(
            [str(bins["leanchecker-paranoid"]), "--from-export", str(ndjson_path)],
            root,
            env,
            "leanchecker-paranoid --from-export",
        )
        lcp_line = lcp_out.strip().splitlines()[-1] if lcp_out.strip() else "exit 0"
        emit(f"      K3 `leanchecker-paranoid --from-export`: {lcp_line}")
        report["leanchecker_paranoid_from_export"] = lcp_line

        if args.fresh:
            run_checked(
                [str(bins["lake"]), "env", str(bins["leanchecker"]), "--fresh", MAIN_MODULE],
                root,
                env,
                "lake env leanchecker --fresh",
            )
            emit(f"      `lake env leanchecker --fresh {MAIN_MODULE}`: exit 0")
            report["leanchecker_fresh"] = "exit 0"

        if "nanoda_bin" in bins:
            cfg_path = workdir / "nanoda_config.json"
            cfg_path.write_text(
                json.dumps(
                    {
                        "export_file_path": str(ndjson_path),
                        "permitted_axioms": sorted(ALLOWED_AXIOMS),
                        "unpermitted_axiom_hard_error": True,
                        "nat_extension": True,
                        "string_extension": True,
                        "pp_to_stdout": True,
                        "print_success_message": True,
                        "num_threads": args.threads,
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )
            nanoda_out = run_checked([str(bins["nanoda_bin"]), str(cfg_path)], root, env, "nanoda_bin")
            last_line = nanoda_out.strip().splitlines()[-1] if nanoda_out.strip() else "exit 0"
            emit(f"[6/6] K4 `nanoda_bin`: {last_line}")
            report["nanoda_bin"] = last_line
            report["nanoda_stdout"] = nanoda_out.strip()
        elif args.allow_missing_nanoda:
            emit("[6/6] `nanoda_bin` skipped (--allow-missing-nanoda)")
        else:
            raise FileNotFoundError("`nanoda_bin` not found in `lake env`")

        if args.archive:
            gz_sha = write_gzip_archive(ndjson_path, args.archive.resolve())
            emit(f"      Wrote archive {args.archive} (sha256={gz_sha})")
            report["archive_sha256"] = gz_sha

    elapsed = time.monotonic() - t0
    report["elapsed_seconds"] = round(elapsed, 2)
    require(digest == source_digest(root), "Project inputs changed during the audit")
    full = not args.skip_build and "nanoda_bin" in report and "leanchecker_paranoid_from_export" in report
    report["mode"] = "full-4k-replay" if full else "partial-replay"
    emit(f"ALL 4/4 KERNEL CHECKS PASSED in {elapsed:.1f}s" if full else
         f"PARTIAL REPLAY finished in {elapsed:.1f}s.")
    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    if args.report_out:
        args.report_out.parent.mkdir(parents=True, exist_ok=True)
        full_text = "\n".join(log_lines) + "\n\n--- RAW #print axioms ---\n" + raw_axioms.strip() + "\n"
        args.report_out.write_text(full_text, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
