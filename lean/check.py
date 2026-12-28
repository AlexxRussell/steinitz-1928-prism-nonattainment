"""Verify the prism proof in an empty build directory with unmodified Lean 4.33.1."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from time import monotonic

ROOT = Path(__file__).resolve().parent
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PINS = {
    "sources.json": "3772757a7958e1210828ac293d2fc4cfe8d3f89cae225deac9686873bc5eb282",
    "modules.txt": "d6e93bc0780f0cefcc598044b0ef8cb6bd9f38f0de6f07e6cf9864bf6e6980bb",
    "statement.txt": "1a6a24563bee0adb48d993c05c515b5962cde022c08f0f817a44ec657c3aa239",
    "lake-manifest.json": "1eda917741294a01da6acd40601bf3e9a6909da9c8125b05aa0dd635018eccd0",
    "lakefile.toml": "fe503cd8b7cc74b3b4bfd09270e897de97d3b9152d125c7c69831a768816fbd5",
}
PROBE = "RefereeIndependentCheck"
PROBE_SHA256 = "353719809bca5fd50fd1cb4235b9cac10e0beeb67490eaa3ff7acdfe85884c2a"
ROOTS = {
    "Verify": {"steinitz_prism", "steinitz_prism_boundary", "steinitz_six_reference",
               "steinitz_prism_unoriented", "steinitz_prism_full"},
    "SteinitzPrism.Closing": {"steinitz_prism_labels", "steinitz_prism_margin"},
    PROBE: {PROBE + ".frozen_target_binding"},
}
OPTIONS = ["-DwarningAsError=true", "-t0", "-j2"]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def source_name(module):
    return module.replace(".", "/") + ".lean"


def verify_sources():
    for filename, expected in PINS.items():
        p = ROOT / filename
        require(p.is_file() and not p.is_symlink() and digest(p) == expected,
                "Changed or missing file " + filename)
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
            "Unexpected toolchain")
    manifest = json.loads((ROOT / "sources.json").read_bytes())
    modules = (ROOT / "modules.txt").read_text(encoding="utf-8").splitlines()
    files = [*ROOT.glob("*.lean"), *(ROOT / "SteinitzPrism").rglob("*.lean")]
    require(set(manifest) == {p.relative_to(ROOT).as_posix() for p in files}
            == {source_name(m) for m in modules}, "The source file set changed")
    require(len(modules) == len(manifest) == 147, "Incorrect file count")
    deps = {}
    for m in modules:
        path = ROOT / source_name(m)
        require(not path.is_symlink() and path.resolve() == path
                and manifest[source_name(m)] == digest(path), "Source changed in " + m)
        imports = re.findall(r"^(?:public )?import ([a-zA-Z0-9_.]+)",
                             path.read_text(encoding="utf-8"), re.M)
        local = [k for k in imports if k.split(".")[0] not in {"Mathlib", "Std", "Init"}]
        require(set(local) <= set(deps), "Undeclared or late import in " + m)
        deps[m] = {m}.union(*(deps[k] for k in local))
    require(len(deps["Verify"]) == 144 and deps["SteinitzPrism.Closing"] == set(modules),
            "Incomplete dependency closure")
    statement = (ROOT / "statement.txt").read_text(encoding="utf-8").strip()
    probe = ("import Verify\n\nnamespace RefereeIndependentCheck\n\n"
             "theorem frozen_target_binding : " + statement + " :=\n"
             "  steinitz_prism_full\n\nend RefereeIndependentCheck\n\n"
             "#print axioms RefereeIndependentCheck.frozen_target_binding\n")
    require(sha256(probe.encode()).hexdigest() == PROBE_SHA256, "The binding changed")
    return modules, probe


def output(cmd, cwd=ROOT, env=None):
    return subprocess.check_output(cmd, cwd=cwd, env=env, text=True, timeout=45).strip()


def tools_and_dependencies(packages):
    prefix = Path(output(["lean", "--print-prefix"])).resolve()
    tools = prefix / "bin"
    version = output([tools / "lean", "--version"])
    require(version.startswith("Lean (version 4.33.1,") and "commit " + COMMIT in version,
            "Unexpected compiler " + version)
    require((tools / "leanchecker").is_file(), "Stock leanchecker is required")
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    env["PATH"] = str(tools) + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = "2"
    env["GIT_OPTIONAL_LOCKS"] = "0"
    require(Path(output(["lean", "--print-prefix"], env=env)).resolve() == prefix,
            "Mismatched Lean executable on PATH")
    paths = []
    dependencies = {}
    for pkg in json.loads((ROOT / "lake-manifest.json").read_bytes())["packages"]:
        name = pkg["name"]
        p = packages.resolve() / name
        require((p / ".git").exists(), "Missing Git checkout for " + name)
        rev = output(["git", "rev-parse", "HEAD"], p, env)
        require(rev == pkg["rev"], "Wrong revision for " + name)
        subprocess.run(["git", "diff", "--quiet", "--no-ext-diff", "HEAD", "--"],
                       cwd=p, env=env, check=True, timeout=120)
        dependencies[name] = rev
        lib = p / ".lake/build/lib/lean"
        if lib.is_dir():
            paths.append(lib)
            for reserved in ("SteinitzPrism", "Verify.olean", PROBE + ".olean"):
                require(not (lib / reserved).exists(), "A dependency shadows " + reserved)
    require(any((p / "Mathlib").is_dir() for p in paths),
            "Missing Mathlib build. Fetch its cache or specify --packages.")
    print(version, flush=True)
    return tools, version, env, paths, dependencies


def axiom_report(text, module):
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
    expected = ROOTS.get(module, set())
    require({n for n, _ in reports} == expected and len(expected) == len(reports),
            "Unexpected axiom report for " + module)
    result = {}
    for name, names in reports:
        axioms = {s.strip() for s in names.split(",") if s.strip()}
        require(axioms == ALLOWED, "Axiom mismatch for " + name)
        result[name] = sorted(axioms)
    return result


def run_check(args):
    start = monotonic()
    modules, probe = verify_sources()
    print("147 sources and the independent theorem type match.", flush=True)
    if args.files_only:
        return
    tools, version, env, libs, pins = tools_and_dependencies(args.packages)
    if args.prerequisites:
        print("Pinned toolchain and dependencies found. No proof check requested.")
        return
    if args.report:
        require(not args.report.exists(), "The report path must be new.")
    records, roots, objects = [], {}, {}
    with tempfile.TemporaryDirectory(prefix="prism-lean-") as work:
        build = Path(work).resolve()
        env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *libs]))
        (build / source_name(PROBE)).write_bytes(probe.encode())

        def run(executable, module, args, fresh=False):
            before = monotonic()
            test = subprocess.run([tools / executable, *args], cwd=build, env=env,
                                  text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  timeout=10800 if fresh else 3600)
            elapsed = round(monotonic() - before, 3)
            if test.stdout:
                print(test.stdout, end="", flush=True)
            test.check_returncode()
            if executable == "lean":
                roots.update(axiom_report(test.stdout, module))
            else:
                expected = "replaying " + module + (" with --fresh" if fresh else "")
                require(expected in test.stdout.splitlines(), "Missing replay for " + module)
            records.append(dict(program=executable, module=module, fresh=fresh, seconds=elapsed,
                                return_code=test.returncode))

        all_modules = modules + [PROBE]
        for i, module in enumerate(all_modules, 1):
            print(f"[{i}/{len(all_modules)}] {module}", flush=True)
            root = build if module == PROBE else ROOT
            src = root / source_name(module)
            obj = build / (module.replace(".", "/") + ".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            run("lean", module, [*OPTIONS, "-R", root, "-o", obj, src])
            objects[module] = digest(obj)
        require(set(roots) == set.union(*ROOTS.values()), "Not all roots were checked")
        if not args.quick:
            for module in all_modules:
                run("leanchecker", module, ["-v", module])
            # The final extension imports Verify. The independent type check
            # imports only Verify, so both graphs are replayed from scratch.
            for module in ("SteinitzPrism.Closing", PROBE):
                print("Transitive replay of " + module, flush=True)
                run("leanchecker", module, ["--fresh", "-v", module], fresh=True)
        require(verify_sources() == (modules, probe), "Inputs changed during the check")
        for m, h in objects.items():
            require(digest(build / (m.replace(".", "/") + ".olean")) == h,
                    "Compiled module changed during verification " + m)
        require(digest(build / source_name(PROBE)) == PROBE_SHA256, "Changed binding")
    report = dict(status="COMPILED" if args.quick else "KERNEL_REPLAY_PASS",
                  lean=version, dependencies=pins, flags=OPTIONS, sources_sha256=PINS["sources.json"],
                  probe_sha256=PROBE_SHA256, check_sha256=digest(Path(__file__)),
                  axioms=roots, commands=records, objects=objects, seconds=round(monotonic()-start, 2))
    if args.report:
        with args.report.open("x", encoding="utf-8") as f:
            json.dump(report, f, indent=2, sort_keys=True)
            f.write("\n")
    print(report["status"], len(objects), "compiled modules,", len(roots), "axiom reports,",
          report["seconds"], "seconds", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                   help="directory containing prebuilt packages at the pinned commits")
    p.add_argument("--report", type=Path, help="new JSON file for the completed check")
    g = p.add_mutually_exclusive_group()
    g.add_argument("--files-only", action="store_true", help="only check sources and graph")
    g.add_argument("--prerequisites", action="store_true", help="only check inputs and toolchain")
    g.add_argument("--quick", action="store_true", help="compile and check axioms, omit replays")
    run_check(p.parse_args())


if __name__ == "__main__":
    main()
