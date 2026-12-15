"""Run every program in this folder and compare its output with ../outputs/<name>.txt.

Usage (from this folder):  python run_all.py
Python 3.10 or newer, standard library only. Each program is run with the same
interpreter that runs this script. The exit status is 0 only if every output
matches its saved copy exactly (line endings are ignored).
"""
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SAVED = HERE.parent / "outputs"

PROGRAMS = [
    "paper_checks",
    "residual_bound",
    "limit_map_controls",
    "poker_solo_equilibrium",
    "poker_plan_fibers",
    "poker_security",
    "poker_bluff_seat1",
    "poker_partnerships",
    "poker_coalition_values",
    "bargaining_threat",
    "strategic_tests",
    "majority_path",
    "balance_bound",
    "balance_regret",
    "forecast_learning",
    "private_records",
    "private_means",
    "returns_beliefs",
    "strict_equilibrium",
    "cyclic_labels",
    "one_cell_transfer",
    "nash_map_cycles",
    "thesis_bound",
    "singular_examples",
    "weak_mesh",
    "demand_smoothing_illustration",
]


def normalize(text):
    return text.replace("\r\n", "\n")


def main():
    if sys.version_info < (3, 10):
        raise SystemExit("Python 3.10 or newer is required.")
    passed = 0
    start = time.perf_counter()
    for name in PROGRAMS:
        t0 = time.perf_counter()
        run = subprocess.run(
            [sys.executable, "-I", "-B", "-X", "utf8", f"{name}.py"],
            cwd=HERE, capture_output=True)
        seconds = time.perf_counter() - t0
        out = normalize(run.stdout.decode("utf-8"))
        saved_file = SAVED / f"{name}.txt"
        if not saved_file.exists():
            status = "MISSING OUTPUT FILE"
        elif run.returncode != 0:
            status = f"FAILED (exit {run.returncode})"
        elif out != normalize(saved_file.read_text(encoding="utf-8")):
            status = "DIFFERS"
        else:
            status = "OK"
            passed += 1
        print(f"{status:<22} {name:<32} {seconds:7.1f} s", flush=True)
        if status != "OK" and run.stderr:
            print(normalize(run.stderr.decode("utf-8", "replace")).rstrip())
    total = time.perf_counter() - start
    print(f"{passed} of {len(PROGRAMS)} programs match their saved outputs "
          f"({total:.0f} s in total).")
    return 0 if passed == len(PROGRAMS) else 1


if __name__ == "__main__":
    sys.exit(main())
