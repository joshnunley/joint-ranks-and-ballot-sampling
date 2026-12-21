"""Deliberately damage temporary copies of files and of the manifest."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from replay import ROOT,inventory,validate,sources


def require_rejection(fn,root,label):
    try:
        fn(root)
    except ValueError:
        print("detected",label)
        return
    raise RuntimeError("accepted "+label)


def test():
    with TemporaryDirectory() as folder:
        root = Path(folder)
        for name in [*inventory(ROOT),"SHA256SUMS"]:
            dest = root/name
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes((ROOT/name).read_bytes())
        validate(root)
        sources(root)
        for name in ["lean/TableRule.lean","lean/SampleRule.lean","lean/Precision.lean",
                     "tests/KernelReplay.lean","records/lean.log","examples/rank_tensors.py"]:
            p=root/name
            old=p.read_bytes()
            p.write_bytes(old+b"\n")
            require_rejection(validate,root,"changed "+name)
            p.write_bytes(old)
        files = root/"lean/modules.txt"
        old=files.read_text()
        files.write_text(old.replace("RankCharge.lean\n",""))
        require_rejection(sources,root,"unlisted Lean file")
        files.write_text(old)
        manifest=root/"SHA256SUMS"
        rows=manifest.read_text().splitlines(True)
        manifest.write_text("".join(rows[1:]))
        require_rejection(validate,root,"missing digest")
        manifest.write_text("".join(rows+rows[:1]))
        require_rejection(validate,root,"duplicate digest")


if __name__=="__main__":
    test()
