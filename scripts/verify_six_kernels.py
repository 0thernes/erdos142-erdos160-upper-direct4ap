#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Original Solution verifier with optional external checkers and a negative test
for Pillar 6 (`06_Erdos160_Upper_and_Direct4AP`).
"""

import json
import os
import pathlib
import re
import subprocess
import tempfile
import time

from replay_strict import ORIGINAL, check_report

ROOT = pathlib.Path(__file__).resolve().parent.parent
TOOLCHAIN_BIN = pathlib.Path(subprocess.check_output(
    ["lean", "--print-prefix"], cwd=ROOT, text=True
).strip()) / "bin"
SUFFIX = ".exe" if os.name == "nt" else ""

LEAN_PATH = str(ROOT / ".lake" / "build" / "lib" / "lean")

ENV = os.environ.copy()
ENV["PATH"] = f"{TOOLCHAIN_BIN}{os.pathsep}" + ENV.get("PATH", "")
ENV["LEAN_PATH"] = LEAN_PATH

RESULTS = []



def run_step(name, cmd, cwd=ROOT, timeout=600, env=ENV, stdout_file=None):
    t0 = time.time()
    print(f"\n=== [{name}] ===")
    print("CMD:", " ".join(str(c) for c in cmd))
    if stdout_file is not None:
        with open(stdout_file, "wb") as fh:
            proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=fh, stderr=subprocess.PIPE, timeout=timeout)
        stderr_txt = proc.stderr.decode("utf-8", errors="replace")
        stdout_txt = f"<written to {stdout_file} ({os.path.getsize(stdout_file)} bytes)>"
    else:
        proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
        stdout_txt = proc.stdout.decode("utf-8", errors="replace")
        stderr_txt = proc.stderr.decode("utf-8", errors="replace")
    dt = time.time() - t0
    ok = (proc.returncode == 0)
    print(f"EXIT={proc.returncode} ({dt:.2f}s)")
    if stdout_txt.strip():
        print(stdout_txt[:2500])
    if stderr_txt.strip():
        print("STDERR:", stderr_txt[:2000])
    RESULTS.append({"name": name, "ok": ok, "rc": proc.returncode, "seconds": round(dt, 2)})
    return ok, stdout_txt, stderr_txt


def main():
    if not __debug__:
        raise RuntimeError("Remove -O and PYTHONOPTIMIZE to enable verification")
    export_dir = ROOT / ".lake" / "replay"
    export_dir.mkdir(parents=True, exist_ok=True)
    for program in ("leanchecker", "leanchecker-paranoid", "lean4lean", "leanexport", "con-leche", "con-ron", "nanoda_bin"):
        if not (TOOLCHAIN_BIN / (program + SUFFIX)).is_file():
            print(f"Unavailable in toolchain: {program}")
    if not (TOOLCHAIN_BIN / ("leanexport" + SUFFIX)).is_file():
        print("Export-based checks will be skipped")

    ok, _, _ = run_step("1. Primary Lean 4.35.0 kernel (lake build)",
                        ["lake", "build", "Erdos160Direct4AP", "Solution", "VerifyAxioms"])
    assert ok, "Primary lake build failed"

    ok, ax_out, _ = run_step("1b. Verbatim #print axioms audit (lean VerifyAxioms.lean)",
                             [str(TOOLCHAIN_BIN / ("lean" + SUFFIX)), str(ROOT / "VerifyAxioms.lean")])
    assert ok, "VerifyAxioms.lean failed"
    (export_dir / "verify_axioms_output.txt").write_text(ax_out, encoding="utf-8")
    check_report(ax_out, {"Erdos160Direct4AP.Palomar." + name for name in ORIGINAL})
    ax_ok = True
    RESULTS.append({"name": "Axiom Policy Audit (<= [propext, Classical.choice, Quot.sound])",
                    "ok": ax_ok, "rc": 0 if ax_ok else 1, "seconds": 0.0})

    banned = ["sorry", "admit", "native_decide", "bv_decide", "unsafe", "partial"]
    proof_files = sorted(ROOT.glob("Erdos160Direct4AP/*.lean")) + [ROOT / "Erdos160Direct4AP.lean", ROOT / "Solution.lean"]
    hygiene_ok = True
    for pf in proof_files:
        txt = pf.read_text(encoding="utf-8")
        lines = []
        in_block = False
        for line in txt.splitlines():
            s = line
            if "/-" in s:
                in_block = True
            if not in_block:
                s = s.split("--", 1)[0]
                lines.append(s)
            if "-/" in line:
                in_block = False
        code = "\n".join(lines)
        for tok in banned:
            if re.search(rf"\b{tok}\b", code):
                print(f"HYGIENE VIOLATION: {tok!r} in {pf}")
                hygiene_ok = False
        for line in lines:
            if line.lstrip().startswith("axiom "):
                print(f"HYGIENE VIOLATION: custom axiom in {pf}: {line}")
                hygiene_ok = False
    print(f"\n=== [Static Hygiene Scan ({len(proof_files)} proof files)] === PASS={hygiene_ok}")
    RESULTS.append({"name": "Static Hygiene Scan", "ok": hygiene_ok, "rc": 0 if hygiene_ok else 1, "seconds": 0.0})
    assert hygiene_ok

    if (TOOLCHAIN_BIN / ("leanchecker" + SUFFIX)).exists():
        ok, _, _ = run_step("2. leanchecker --fresh Solution",
                            [str(TOOLCHAIN_BIN / ("leanchecker" + SUFFIX)), "--fresh", "Solution"], timeout=600)
        assert ok

    if (TOOLCHAIN_BIN / ("leanchecker-paranoid" + SUFFIX)).exists():
        ok, _, _ = run_step("3. leanchecker-paranoid --fresh Solution",
                            [str(TOOLCHAIN_BIN / ("leanchecker-paranoid" + SUFFIX)), "--fresh", "Solution"], timeout=600)
        assert ok

    if (TOOLCHAIN_BIN / ("lean4lean" + SUFFIX)).exists():
        ok, _, err = run_step("4. lean4lean --fresh Solution",
                              [str(TOOLCHAIN_BIN / ("lean4lean" + SUFFIX)), "--fresh", "Solution"], timeout=300)
        if not ok and "incompatible header" not in err:
            assert ok, "lean4lean failed with unexpected error"

    export_path = export_dir / "Solution.export"
    if (TOOLCHAIN_BIN / ("leanexport" + SUFFIX)).exists():
        ok, _, _ = run_step("5a. leanexport Solution",
                            [str(TOOLCHAIN_BIN / ("leanexport" + SUFFIX)), "Solution"],
                            stdout_file=export_path, timeout=600)
        assert ok

        if (TOOLCHAIN_BIN / ("con-leche" + SUFFIX)).exists():
            ok, _, _ = run_step("5b. con-leche --verified Solution.export",
                                [str(TOOLCHAIN_BIN / ("con-leche" + SUFFIX)), "--verified", str(export_path)],
                                timeout=600)
            assert ok

        if (TOOLCHAIN_BIN / ("con-ron" + SUFFIX)).exists():
            ok, _, _ = run_step("6. con-ron --verified Solution.export",
                                [str(TOOLCHAIN_BIN / ("con-ron" + SUFFIX)), "--verified", str(export_path)],
                                timeout=600)
            assert ok

        if (TOOLCHAIN_BIN / ("nanoda_bin" + SUFFIX)).exists():
            cfg_path = export_dir / "nanoda_config.json"
            cfg = {
                "export_file_path": str(export_path),
                "use_stdin": False,
                "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                "unpermitted_axiom_hard_error": False,
                "nat_extension": True,
                "string_extension": True,
                "print_success_message": True,
            }
            cfg_path.write_text(json.dumps(cfg, indent=2), encoding="utf-8")
            ok, _, _ = run_step("7. nanoda_bin Solution.export",
                                [str(TOOLCHAIN_BIN / ("nanoda_bin" + SUFFIX)), str(cfg_path)],
                                timeout=900)
            assert ok

    ch_txt = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    sol_txt = (ROOT / "Solution.lean").read_text(encoding="utf-8")
    comp = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    names = ["Erdos160Direct4AP.Palomar." + name for name in ORIGINAL]
    assert comp["theorem_names"] == names, "Comparator target list differs from expected list"
    for short in ORIGINAL:
        # A local let binding in target 7 also contains ':='.
        # A top-level statement ends with ':=' or ':= by' on its own line end.
        pattern = rf"^theorem {short}\b.*?(?= :=(?: by)?$)"
        left = re.findall(pattern, ch_txt, re.MULTILINE | re.DOTALL)
        right = re.findall(pattern, sol_txt, re.MULTILINE | re.DOTALL)
        assert len(left) == 1 and left == right, f"Signature mismatch for {short}"
    print(f"{len(names)} matching theorem signatures")
    RESULTS.append({"name": "Challenge/Solution Exact Signature Match", "ok": True, "rc": 0, "seconds": 0.0})

    print("\n=== [9. Live Negative Tamper Test] ===")
    with tempfile.TemporaryDirectory() as td:
        tamper = pathlib.Path(td) / "TamperTest.lean"
        def compile_example(value):
            tamper.write_text(
                "import Erdos160Direct4AP\n"
                f"example : Erdos160Direct4AP.shellBool 4 2 5 5 21 = {value} := by decide\n",
                encoding="utf-8",
            )
            return subprocess.run([str(TOOLCHAIN_BIN / ("lean" + SUFFIX)), str(tamper)],
                                  cwd=ROOT, env=ENV, capture_output=True, encoding="utf-8", timeout=60)

        control = compile_example("true")
        assert control.returncode == 0, (control.stdout, control.stderr)
        proc = compile_example("false")
        diagnostic = proc.stdout + proc.stderr
        assert proc.returncode != 0 and "decide" in diagnostic and "false" in diagnostic, diagnostic
        RESULTS.append({"name": "Negative test (false shell membership equality rejected)", "ok": True, "rc": proc.returncode, "seconds": 0.0})

    report_path = export_dir / "six_kernel_report.json"
    report_path.write_text(json.dumps(RESULTS, indent=2), encoding="utf-8")
    print("\n" + "=" * 60)
    print("Executed checks for the original solution (incompatible checks count as failed):")
    for r in RESULTS:
        print(f"  [{'PASS' if r['ok'] else 'FAIL'}] {r['name']} ({r['seconds']}s)")


if __name__ == "__main__":
    main()
