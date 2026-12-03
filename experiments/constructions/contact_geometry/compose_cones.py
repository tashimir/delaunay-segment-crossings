# A sampled disk and two cones at a change of contacts.
import argparse
import io
import subprocess
import tempfile
from pathlib import Path

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

ROOT = Path(__file__).resolve().parent


def illustration(output):
    with tempfile.TemporaryDirectory() as work:
        subprocess.run(["pdflatex", "-halt-on-error", "-interaction=batchmode",
                        "-output-directory", work, str(ROOT / "sampled_cones.tex")], check=True)
        writer = PdfWriter(clone_from=Path(work) / "sampled_cones.pdf")
        layer = io.BytesIO()
        drawing = Canvas(layer, pagesize=(442.202, 175.747), invariant=True)
        drawing.drawImage(str(ROOT / "double_cone.png"), 259.2, 13.8, 171.255, 134.1375)
        blue, green, ink, brown = map(HexColor, ("#246074", "#315D50", "#243A43", "#8E3D19"))

        def dot(x, y, color, radius):
            drawing.setFillColor(color)
            drawing.circle(x, y, radius, stroke=0, fill=1)

        def label(x, y, string, color, font, size):
            drawing.setFillColor(color)
            drawing.setFont(font, size)
            drawing.drawString(x, y, string)

        for y, color, sign, symbol_size, dx, dy in [
            (139.2698, blue, "+", 6.9, 12.2, -2.7),
            (24.81239, green, "–", 6.6, 12.4, -4.0),
        ]:
            dot(344.8275, y, color, 1.62)
            label(350.8275, y - (0.5 if sign == "+" else 2), "X", ink, "Times-Italic", 9.2)
            label(344.8275 + dx, y + dy, sign, ink, "Times-Roman", symbol_size)
        dot(344.8275, 86.28027, ink, 1.62)
        label(349.4275, 85.18027, "y", ink, "Times-Italic", 8.7)
        label(315.4275, 73.68388, "D", blue, "Times-Italic", 9.2)
        label(410.2425, 89.54727, "H", blue, "Times-Italic", 9.2)
        drawing.setLineWidth(0.39)
        drawing.setStrokeColor(brown)
        for points in (((364.305, 96.76874), (385, 118), (398, 118)),
                       ((343.3575, 66.85077), (380, 52), (388, 52))):
            path = drawing.beginPath()
            path.moveTo(*points[0])
            path.lineTo(*points[1])
            path.lineTo(*points[2])
            drawing.drawPath(path)
        dot(343.3575, 66.85077, brown, 0.78)
        label(399, 120, "B(y, bt)", brown, "Times-Italic", 9.2)
        label(389, 49.6, "lower cap", brown, "Helvetica", 7.1)
        drawing.save()
        writer.pages[0].merge_page(PdfReader(layer).pages[0])
        writer.write(output)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("output", type=Path)
    illustration(cli.parse_args().output)

