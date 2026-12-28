"""Check agreement of the paper, the arithmetic input and the Lean constants.

Only the Python standard library is needed. This compares data, not proofs.
"""
import ast
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def text(name):
    return (ROOT / name).read_text(encoding="utf-8")


def lean(name):
    return text("lean/SteinitzPrism/" + name + ".lean")


def compact(s):
    return "".join(s.split())


def integers(s):
    return list(map(int, re.findall(r"-?\d+", s)))


def controls(data):
    pairs = data["pairs"]
    require(pairs == [(20059, 10000, 1, 1), (7, 3, 19, 20)], "constants")
    grid = lean("BoxGrid")
    cycle = compact(text("paper/cycle.tex"))
    for phase, (a, b, c, d) in zip((6, 7), pairs, strict=True):
        definition = f"def check{phase} (u : Panel) := u.test (Fr.rat {a} {b}) (Fr.rat {c} {d})"
        require(definition in grid, "Lean phase")
        require(f"({Q(a,b)},{Q(c,d)})&" in cycle, "paper phase")

    table = [integers(ln) for ln in text("paper/controls.tex").splitlines()
             if ln.startswith(r"\textcolor")]
    require(len(table) == 56 and all(len(r) == 14 for r in table), "table dimensions")
    rows = [r[:7] for r in table] + [r[7:] for r in table]
    require([r[0] for r in rows] == list(range(1, 113)), "table order")
    require([v for r in rows for v in r[1:]] == list(map(int, data["controls"].split())),
            "printed control data")
    panels = lean("BoxTables")
    specs = [ln.split("&") for ln in text("paper/certificate.tex").splitlines()
             if re.match(r"^[1-5] *&", ln)]
    require(len(specs) == 5, "table of boxes")
    first = 1
    for i, (spec, box, block) in enumerate(zip(specs, data["boxes"], data["controls"].split("\n\n"),
                                               strict=True)):
        x, y = [list(map(Q, v.strip().strip("$[]").split(","))) for v in spec[1:3]]
        j = int(spec[3])
        require(int(spec[0]) == i+1 and tuple([16*u for u in x]+[2*u for u in y]+[j]) == box,
                "box coordinates")
        last = first + 8*(j+1)-1
        require(spec[4].strip() == f"{first}--{last}", "block range")
        first = last + 1
        total = int(spec[5]) + int(spec[6].strip(" \t\\"))
        require(total == 24*(25+j)*36, "number of coefficient rows")
        body = panels.split(f"def panel{i} : Panel :=")[1].split(f"theorem panel{i}_ok")[0]
        require(body.count(["", ".lin", ".quad", ".cubic"][j]) == 2, "degree")
        require(integers(body) == list(box[:4])+list(map(int, block.split())), "Lean controls")
        for phase in (6, 7):
            claim = f"panel{i}_pass{phase} : check{phase} panel{i} = true := by decide +kernel"
            require(claim in lean(f"Cells{phase}{i}"), "missing kernel evaluation")
    require(first == 113, "last block")


def reference(data, code):
    paper = text("paper/comparison.tex")
    table = [tuple(integers(ln)) for ln in paper.splitlines() if re.match(r"^\$[crst]\$ *&", ln)]
    require(table == data["normals"], "printed normals")
    c, r, s, t = table

    def turn(row):
        a, b, e, f = row
        return a, -b, -e, f

    normals = [c, turn(c), r, s, t, turn(t), turn(s), turn(r)]
    source = lean("Comparators")
    raw = source.split("def q20NormalInt :")[1].split("def q20Normal (")[0]
    actual = [integers(ln) for ln in raw.splitlines() if "=>" in ln]
    require(actual == [[i, *u] for i, u in enumerate(normals)], "Lean normals")
    require(all(x*x+y*y+z*z == d*d and d > 0 for x, y, z, d in normals), "unit normals")
    formula = source.split("theorem q20_volume_exact :")[1].split(":= by")[0].split("q20Volume =")[1]
    a, b = integers(formula)
    v = Q(a, b)
    require(f"V==F({a},{b})" in compact(code), "arithmetic volume")
    require(r"\frac{" + str(a) + "}{" + str(b) + "}" in compact(paper), "printed volume")
    require(f"({a}:ℝ)/{b}" in compact(text("lean/Verify.lean")), "main theorem volume")
    require(v > 0 and 3*(Q(20059, 10000)*v)**2 < 24**2, "comparison")
    return str(v)


def directions():
    paper = text("paper/cycle.tex")
    triples = re.findall(r"\\unit\{(\d+),(\d+)\}\{(\d+)\}", paper)
    vectors = [(Q(1), Q(0))] + [(Q(int(a), int(d)), Q(int(b), int(d))) for a, b, d in triples]
    vectors += [(-a, b) for a, b in reversed(vectors)]
    raw = lean("SharpCycle").split("def sharpVec")[1].split("def signedSharpVec")[0]
    data = [tuple(map(Q, compact(line.split("=>")[1]).strip("()").split(",")))
            for line in raw.splitlines() if "=>" in line]
    require(vectors == data and len(data) == 8, "cycle directions")
    require(all(a*a+b*b == 1 for a, b in data), "unit directions")
    least = min(a*c+b*d for (a, b), (c, d) in zip(data, data[1:]))
    require(least > Q(9, 10) and str(least) in paper, "adjacent dot product")
    return str(least)


def main():
    code = text("arithmetic/certificate.py")
    raw = code.split("# Input\n")[1].split("# End input")[0]
    data = {item.targets[0].id: ast.literal_eval(item.value) for item in ast.parse(raw).body}
    controls(data)
    print(json.dumps(dict(input_sha256=sha256(raw.encode()).hexdigest(), boxes=5, controls=112,
                          comparison_volume=reference(data, code), least_dot=directions()),
                     sort_keys=True))


if __name__ == "__main__":
    main()
