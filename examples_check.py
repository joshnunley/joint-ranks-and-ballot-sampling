"""Run every example and mathematical check. No network or TeX is needed."""
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def run():
    if sys.version_info < (3,10):
        raise SystemExit("Python 3.10 or newer is needed.")
    env = os.environ.copy()
    env.pop("PYTHONOPTIMIZE", None)
    env.update(PYTHONHASHSEED="0", PYTHONDONTWRITEBYTECODE="1")
    count = 0
    for which in ("checks", "examples"):
        for path in sorted((ROOT/which).glob("*.py")):
            if path.name == "chains.py":  # shared import
                continue
            print("\n"+path.relative_to(ROOT).as_posix(),flush=True)
            subprocess.run([sys.executable, "-B", str(path)], cwd=ROOT, env=env, check=True)
            count+=1
    print(f"\nPassed {count} programs with assertions enabled.")


if __name__=="__main__":
    run()

