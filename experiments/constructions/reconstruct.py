# Reconstruct the Delaunay walks, paraboloid lift and supporting contacts of an analytic link.
import argparse
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from slab_style import paint

SOURCE = Path(__file__).absolute().parent


def compile_figure(directory, name, passes=1):
    for _ in range(passes):
        run = subprocess.run(
            ["pdflatex", "-halt-on-error", "-interaction=nonstopmode", name + ".tex"],
            cwd=directory,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        if run.returncode:
            raise RuntimeError(run.stdout.decode(errors="replace")[-2500:])


def main():
    parser = argparse.ArgumentParser(description="Geometric constructions for Delaunay crossings.")
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory() as folder:
        work = Path(folder)
        for script in ("ellipsoidal_slab", "analytic_link"):
            subprocess.run(
                [sys.executable, "-B", str(SOURCE / (script + ".py")), "--output", str(work)],
                check=True,
            )
        subprocess.run(
            [sys.executable, "-B", str(SOURCE / "verify_tetrahedra.py"), str(work)], check=True
        )
        subprocess.run(
            [sys.executable, "-B", str(SOURCE / "verify_lift.py"), "--output", str(work)],
            check=True,
        )
        shutil.copyfile(work / "lifting_heights.csv", args.output / "lifting_heights.csv")
        for extension in ("tex", "pgf"):
            shutil.copyfile(
                SOURCE / f"paraboloid_lifting.{extension}", work / f"paraboloid_lifting.{extension}"
            )
        for name, passes in (
            ("ellipsoidal_slab", 1),
            ("paraboloid_lifting", 1),
            ("analytic_link", 2),
        ):
            compile_figure(work, name, passes)
            if name == "ellipsoidal_slab":
                paint(work / f"{name}.pdf", args.output / f"{name}.pdf")
            else:
                shutil.copyfile(work / f"{name}.pdf", args.output / f"{name}.pdf")
        for name in ("ellipsoidal_slab", "analytic_link"):
            for ending in (".tex", "_geometry.json"):
                shutil.copyfile(work / (name + ending), args.output / (name + ending))


if __name__ == "__main__":
    main()
