"""Recheck the certificates and compile all Lean modules in a fresh directory."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.19.0 executable")
    parser.add_argument("--jobs", type=int, default=2, help="concurrent Lean processes")
    args = parser.parse_args()
    lean = str(Path(args.lean).resolve()) if Path(args.lean).is_file() else args.lean
    env = dict(os.environ, PYTHONIOENCODING="utf-8")

    def run(*cmd):
        subprocess.run(cmd, check=True, cwd=ROOT, env=env)

    run(lean, "--version")
    for script in ("pattern_search.py", "generate_finite_cover.py", "generate_classification.py"):
        print(f"Checking {script}", flush=True)
        run(sys.executable, HERE / script, "--check")

    modules = {p.stem: p for p in HERE.glob("*.lean")}
    todo = {
        name: {line.split()[1] for line in path.read_text(encoding="utf-8").splitlines()
               if line.startswith("import ")} & modules.keys()
        for name, path in modules.items()
    }
    with TemporaryDirectory(prefix="qp4-") as build, ThreadPoolExecutor(args.jobs) as pool:
        env["LEAN_PATH"] = build

        def compile_module(name):
            print(f"Checking {name}", flush=True)
            run(lean, "-DwarningAsError=true", "-o", Path(build) / f"{name}.olean",
                modules[name].relative_to(ROOT))

        while todo:
            ready = sorted(name for name, deps in todo.items() if not deps & todo.keys())
            if not ready:
                raise RuntimeError(f"Circular imports: {todo}")
            list(pool.map(compile_module, ready))
            for name in ready:
                del todo[name]
    print(f"Verified {len(modules)} Lean modules.")


if __name__ == "__main__":
    main()
