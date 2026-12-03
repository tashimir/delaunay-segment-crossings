# Delaunay crossings for random sites on a manifold: match the typeset results to their LaTeX statements and Lean declarations.
import hashlib
import json
from pathlib import Path
import re
import sys
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
FORMAL = ROOT / "delaunay-crossings-lean"
BLOCK = re.compile(rb"\\begin\{(lemma|proposition|corollary|theorem)\}\s*\\label\{([^}]+)\}.*?\\end\{\1\}", re.S)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def verify():
    data = json.loads((FORMAL / "statements.json").read_bytes())
    archive = ROOT / "manuscript-source.zip"
    if digest(archive.read_bytes()) != data["source_sha256"]:
        raise ValueError("Source archive checksum mismatch")
    if len(sys.argv) > 1 and digest(Path(sys.argv[1]).read_bytes()) != data["pdf_sha256"]:
        raise ValueError("Manuscript PDF checksum mismatch")
    with ZipFile(archive) as z:
        tex = {name: z.read(name).replace(b"\r\n", b"\n") for name in z.namelist() if name.endswith(".tex")}
    blocks = {}
    for name, text in tex.items():
        for match in BLOCK.finditer(text):
            label = match[2].decode()
            if label in blocks:
                raise ValueError(f"Duplicate label {label}")
            blocks[label] = (name, digest(match[0]))
    expected = {e["label"]: (e["source"], e["sha256"]) for e in data["results"]}
    if len(expected) != len(data["results"]) or blocks != expected:
        raise ValueError("Numbered statements differ from the index")
    for item in data["results"] + data["other_statements"]:
        lines = tex[item["source"]].splitlines(keepends=True)
        first, last = item["lines"]
        chunk = b"".join(lines[first-1:last])
        if item in data["results"]:
            matches = list(BLOCK.finditer(chunk))
            if len(matches) != 1 or matches[0][2].decode() != item["label"]:
                raise ValueError(f"Source location differs for {item['label']}")
        elif digest(chunk) != item["sha256"]:
            raise ValueError(f"Text differs for {item['name']}")
        leaf = item["declaration"].split(".")[-1]
        code = (FORMAL / item["module"]).read_text(encoding="utf-8")
        if not re.search(r"(?m)^\s*(?:alias|theorem|lemma|abbrev|def)\s+" + re.escape(leaf) + r"(?![\w'])", code):
            raise ValueError(f"Missing declaration {item['declaration']}")
    print(f"Matched {len(blocks)} numbered statements and {len(data['other_statements'])} further passages to their listed declarations.")


if __name__ == "__main__":
    verify()

