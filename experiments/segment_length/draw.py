# Facet crossings retained by concentric subsegments of a straight Delaunay walk.
from fractions import Fraction
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from analyze import FIXED, REPLICATES, ROOT, read_queries

GEOMETRIES = (
    ("disk", "Filled disk"),
    ("ellipse3", "Ellipsoid surface"),
    ("mobile5", r"Quadratic surface in $\mathbb{R}^5$"),
)
FRACTIONS = tuple(reversed(FIXED[:-1]))


def make_table():
    data = read_queries()
    columns = (49, 66.5, 84, 101.5, 119)
    commands = []
    for x, label in zip(columns, FRACTIONS):
        fraction = Fraction(label)
        half_width = 6.5 * float(fraction)
        commands.append(rf"\fractioncolumn{{{x}}}{{{half_width}}}{{{label}}}{{{float(100*fraction):g}}}")
    for index, (case, name) in enumerate(GEOMETRIES):
        y = 28 + 5.7 * index
        full = sum(data[case, 20, rep, "fixed", "1/1"] for rep in REPLICATES)
        commands.append(rf"\geometryrow{{{y}}}{{{name}}}{{{full / len(REPLICATES):.2f}}}")
        for x, label in zip(columns, FRACTIONS):
            part = sum(data[case, 20, rep, "fixed", label] for rep in REPLICATES)
            commands.append(rf"\node[count] at ({x},{y}) {{{100 * part / full:.1f}\%}};")
    return "\n".join(commands)


def main():
    template = (ROOT / "layout.tex").read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory() as directory:
        directory = Path(directory)
        source = template.replace("@@CONTENT@@", make_table())
        (directory / "figure.tex").write_text(source, encoding="utf-8")
        result = subprocess.run(
            ["pdflatex", "-halt-on-error", "-interaction=nonstopmode", "-no-shell-escape", "figure.tex"],
            cwd=directory,
            env=dict(os.environ, SOURCE_DATE_EPOCH="1764547200", FORCE_SOURCE_DATE="1", TZ="UTC"),
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if result.returncode:
            raise RuntimeError(result.stdout.decode(errors="replace")[-3500:])
        shutil.copyfile(directory / "figure.pdf", ROOT / "length_dependence.pdf")


if __name__ == "__main__":
    main()
