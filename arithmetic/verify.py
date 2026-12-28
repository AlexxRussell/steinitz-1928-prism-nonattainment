"""Replay the prism certificate using direct expansion and interpolation.

Run with Python 3.12, NumPy 2.5.5 and python-flint 0.9.0. All tests
remain active in optimized mode. Only local scripts are run.
"""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import ast
import json
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CASES = ("boundary", "certificate", "interpolate")
COUNTS = [(22428,36), (23328,0), (22428,36), (24156,36), (23292,36)]


def require(check, label):
    if not check:
        raise ValueError(label)


def data():
    raw = (HERE / "certificate.py").read_bytes().split(b"# Input\n")[1].split(b"# End input")[0]
    assignments = ast.parse(raw).body
    result = {item.targets[0].id: ast.literal_eval(item.value) for item in assignments}
    require(result["pairs"] == [(20059,10000,1,1), (7,3,19,20)], "phase constants")
    boxes = result["boxes"]
    nets = result["controls"].split("\n\n")
    for (l,h,a,b,j), net in zip(boxes, nets, strict=True):
        require(-22 <= l < h <= 6 and 0 <= a < b <= 2, "box bounds")
        require(1 <= j <= 3 and len(net.split()) == 48*(j+1), "control count")
    for x in range(-22, 6):
        for y in range(2):
            require(sum(l <= x < h and a <= y < b for l,h,a,b,j in boxes) == 1, "box coverage")
    require(sum(len(net.split()) for net in nets) == 112*6, "number of controls")
    return sha256(raw).hexdigest()


def cycle():
    v = [(Q(1),Q(0)), (Q(1540,1709),Q(741,1709)),
         (Q(280,449),Q(351,449)), (Q(1495,6697),Q(6528,6697))]
    v += [(-a,b) for a,b in reversed(v)]
    require(all(a*a+b*b == 1 for a,b in v), "unit directions")
    least = min(a*c+b*d for (a,b),(c,d) in zip(v,v[1:]))
    require(least > Q(9,10) and v[-1] == (-1,0), "cyclic weights")
    return str(least)


def run(name, digest):
    cmd = [sys.executable, "-B"] + (["-O"] if sys.flags.optimize else [])
    proc = subprocess.run(cmd + [str(HERE/(name+".py"))], cwd=HERE,
                          capture_output=True, timeout=1800, check=False)
    require(not proc.returncode and not proc.stderr, (name, proc.returncode, proc.stderr[:500]))
    require(sha256(proc.stdout).hexdigest() == digest, name+" transcript")
    return proc.stdout.decode("utf-8")


def main():
    path = Path(sys.argv[1]) if len(sys.argv) == 2 else HERE / "expected.json"
    expected = json.loads(path.read_text(encoding="utf-8"))
    require(set(expected) == set(CASES), "missing computation")
    input_hash = data()
    minimum_dot = cycle()
    records = {n: run(n, expected[n]) for n in CASES}
    a, b = records["certificate"], records["interpolate"]
    require(b.startswith("input sha256 "+input_hash+"\n"), "interpolation inputs")
    keys = lambda s: re.findall("^[a-f0-9]{64}$", s, re.M)
    require(len(keys(a)) == 2 and keys(a) == keys(b), "normalized coefficient rows")
    for i,(m,z) in enumerate(COUNTS,1):
        require(a.count(f"{i} strict zero failed {m} {z} 0\n") == 2, ("expansion", i))
        require(str([(m,z,0)]*2) in b, ("interpolation", i))
    print(json.dumps({
        "covered_lemmas": ["comparison", "cycle", "coverage", "expansion", "interpolation", "row_agreement"],
        "phase_row_hashes": keys(a), "input_sha256": input_hash, "least_dot": minimum_dot,
        "strict_per_phase": sum(m for m,z in COUNTS), "zero_per_phase": sum(z for m,z in COUNTS),
        "failures": 0
    }, sort_keys=True))


if __name__ == "__main__":
    main()
