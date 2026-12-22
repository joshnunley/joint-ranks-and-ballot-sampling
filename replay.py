"""Check a sealed companion, rebuild Lean, then run the independent tests."""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def inventory(root):
    found = {}
    for first in root.iterdir():
        if first.name in (".git",".lake","SHA256SUMS","__pycache__"):
            continue
        if first.is_symlink():
            raise ValueError("symlink at "+first.name)
        for p in first.rglob("*") if first.is_dir() else [first]:
            if p.is_symlink():
                raise ValueError("symlink at "+str(p))
            if p.is_file() and "__pycache__" not in p.parts:
                found[p.relative_to(root).as_posix()] = digest(p)
    return found


def validate(root):
    expected = {}
    for row in (root/"SHA256SUMS").read_text().splitlines():
        h, name = row.split("  ",1)
        if name in expected or not re.fullmatch(r"[a-f0-9]{64}",h):
            raise ValueError("bad manifest row")
        expected[name] = h
    found = inventory(root)
    if expected.keys()!=found.keys():
        raise ValueError("file inventory differs: "+str(sorted(expected.keys() ^ found.keys())))
    for path,h in found.items():
        if h!=expected[path]:
            raise ValueError("changed "+path)
    return len(expected)


def sources(root):
    pin = json.loads((root/"lake-manifest.json").read_text())
    revs = [p['rev'] for p in pin['packages'] if p['name']=='mathlib']
    if revs != ['0df444a360eaa60ab8c11dca51a86af692955474']:
        raise ValueError("Mathlib pin differs")
    lean = root/"lean"
    files = (lean/"modules.txt").read_text().splitlines()
    names = [p.name for p in lean.glob("*.lean")]
    if sorted(names)!=sorted(files):
        raise ValueError("module list differs")
    seen = set()
    results = []
    for f in files:
        src = (lean/f).read_text()
        imports = re.findall(r"^import (\S+)$",src,re.M)
        for dep in imports:
            if not dep.startswith("Mathlib.") and dep not in seen:
                raise ValueError(f+" missing prior dependency "+dep)
        seen.add(Path(f).stem)
        reports = [n.removeprefix("JointRanks.") for n in re.findall(r"^#print axioms (\S+)$",src,re.M)]
        if not reports or set(reports).intersection(results):
            raise ValueError("missing or repeated reports in "+f)
        results.extend(reports)
    for item in ["certified","interleaved","same_rule","table_guarantee","displayed_bound",
                 "online_regret","finite_sample","sampling_limit_bound","Degree.table_limit",
                 "Reading.pair_limit","Degree.table_iff","Reading.sample_order",
                 "Degree.front_order","Reading.few_reads","Reading.limited_draws",
                 "Degree.draws_iff","Reading.read_order_all","Degree.sharp_lower",
                 "Degree.short_upper","Degree.sharp_limit","Degree.many_draws",
                 "Degree.threshold_iff","Degree.limited_reads","Stationary.accuracy_ratio",
                 "Stationary.level_limit","Degree.sample_precision","Size.size_order",
                 "Size.size_limit","Size.few_voters","Templates.sized_upper",
                 "Templates.population_limit","Templates.population_middle",
                 "Templates.population_iff","Templates.program_value","Templates.edge_eq",
                 "Predict.tables_predict","Predict.field_sharp","Templates.rigidity",
                 "Predict.separation_iff","Predict.separation_sharp",
                 "Stationary.constant_integral","Reading.sample_iff","Reading.budget_iff",
                 "Reading.sample_liminf"]:
        if results.count(item)!=1:
            raise ValueError("missing entry point "+item)
    print(f"Verified source inventory and order, {len(names)} Lean modules, {len(results)} named reports")


def main():
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Enable Python assertions.")
    if sys.version_info < (3,10):
        raise SystemExit("Python 3.10 or newer is required.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preflight", action="store_true",help="only check file integrity and fail-closed tests")
    args=parser.parse_args()
    print("Manifest verified,", validate(ROOT), "files")
    sources(ROOT)
    env = dict(os.environ,PYTHONHASHSEED="0",PYTHONDONTWRITEBYTECODE="1")
    def run(*cmd):
        print("+",*cmd,flush=True)
        subprocess.run(cmd,cwd=ROOT,check=True,env=env)
    run(sys.executable,"-B","tests/inventory.py")
    if args.preflight:
        print("Preflight only. No build or mathematical checks.")
        return
    run("bash","lean/check.sh")
    for src in ("tests/ballots.py","tests/draws.py","examples_check.py"):
        run(sys.executable,"-B",src)
    print("Full companion replay passed.")


if __name__=="__main__":
    main()
