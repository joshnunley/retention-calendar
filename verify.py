"""Build named project modules from source and replay each one in a fresh kernel."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile
from inventory import REPORTS, check_audit, inventory, require

base = Path(__file__).resolve().parent


def run(cmd, work, env):
    result = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    out = result.stdout
    print(out, end='', flush=True)
    require(result.returncode == 0 and "warning:" not in out, f"failed {cmd}")
    return out


def check():
    files = inventory()
    require("LEAN_PATH" in os.environ, "Use lake env python3 verify.py")
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True, cwd=base).strip())
    lean, kernel = (str(prefix / "bin" / n) for n in ("lean", "leanchecker"))
    ver = run([lean, "--version"], base, os.environ)
    require("version 4.34.1," in ver and "5045d0056413266e57c625dcd7c365b10e377c52" in ver,
            "Unexpected Lean release")
    paths = [Path(x).resolve() for x in os.environ["LEAN_PATH"].split(os.pathsep) if x]
    paths = [p for p in paths if p not in (base, base/".lake/build/lib/lean")
             and not (p/"Retention").exists()]
    with tempfile.TemporaryDirectory(prefix="retention-") as directory:
        work = Path(directory).resolve()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *paths])))
        for name, f in files.items():
            (work/f).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(base/f, work/f)
            print("Building", name, flush=True)
            result = run([lean, "-DwarningAsError=true", "-o", str(f.with_suffix(".olean")), str(f)],
                         work, env)
            require("sorryAx" not in result, f"Unfinished proof in {name}")
            if name in REPORTS:
                saved = (base/REPORTS[name]).read_text()
                require(result.split() == saved.split(), f"Changed report in {name}")
            if name == "Audit":
                check_audit(result)
        env["LEAN_NUM_THREADS"] = "1"
        # leanchecker interprets arguments as module prefixes.
        roots = [n for n in files if "." not in n]
        result = run([kernel, "-v", *roots], work, env)
        require(sorted(result.splitlines()) == sorted("replaying " + n for n in files),
                "Wrong replay set")
        print("PASS compiled and replayed", len(files), "modules")


if __name__ == "__main__":
    check()
