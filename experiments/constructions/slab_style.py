# Stroke, transparency and visibility of a segment crossing a tetrahedron in an ellipsoidal slab.
import hashlib
import json
from pathlib import Path

from pypdf import PdfWriter
from pypdf.generic import ArrayObject, ContentStream, DecodedStreamObject, DictionaryObject, FloatObject, NameObject, NumberObject


def geometry_key(operations):
    def value(x):
        if isinstance(x, (FloatObject, NumberObject, float, int)):
            return round(float(x), 4)
        if isinstance(x, (list, ArrayObject)):
            return [value(item) for item in x]
        return str(x)

    drawing = [[op.decode("ascii"), value(operands)] for operands, op in operations]
    return hashlib.sha256(json.dumps(drawing, separators=(",", ":")).encode("utf-8")).hexdigest()


def paint(source, output):
    design = json.loads(Path(__file__).with_name("slab_styles.json").read_text(encoding="utf-8"))
    writer = PdfWriter(clone_from=source)
    page = writer.pages[0]
    geometry = page.get_contents().operations
    if geometry_key(geometry) != design["projected_geometry_sha256"]:
        raise ValueError("The projected drawing differs from the specified pdfTeX rendering.")
    state = page["/Resources"]["/ExtGState"]
    for name, opacity in design["opacity"].items():
        state[NameObject("/" + name)] = DictionaryObject({NameObject(key): FloatObject(v) for key, v in opacity.items()})
    page["/Resources"]["/Font"][NameObject("/SlabLegend")] = DictionaryObject({
        NameObject("/Type"): NameObject("/Font"), NameObject("/Subtype"): NameObject("/Type1"),
        NameObject("/BaseFont"): NameObject("/Helvetica"), NameObject("/Encoding"): NameObject("/WinAnsiEncoding"),
    })
    content = ContentStream(None, writer)
    for layer in design["layers"]:
        for primitive in layer["drawing"]:
            if isinstance(primitive, list):
                first, stop = primitive
                content.operations.extend(geometry[first:stop])
            else:
                vector = DecodedStreamObject()
                vector.set_data(primitive.encode("ascii"))
                content.operations.extend(ContentStream(vector, writer).operations)
    page.replace_contents(content)
    writer.write(output)

