# Unfinished proofs and axiomatic assumptions in Delaunay crossing bounds.
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
FORBIDDEN = {
    "sorry": re.compile(r"(?<![\w.'])sorry(?![\w'])"),
    "admit": re.compile(r"(?<![\w.'])admit(?![\w'])"),
    "axiom declaration": re.compile(r"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|public|noncomputable|unsafe|partial|meta)\s+)*axiom\s"),
    "skipKernelTC": re.compile(r"debug\.skipKernelTC"),
    "unsafe": re.compile(r"(?<![\w.'])unsafe(?![\w'])"),
    "implemented_by": re.compile(r"@\[\s*implemented_by"),
    "extern": re.compile(r"@\[\s*extern"),
    "native_decide": re.compile(r"(?<![\w.'])native_decide(?![\w'])"),
}


def strip_comments_and_strings(text):
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
            continue
        if text.startswith("/-", i):
            depth = 1
            i += 2
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            out.append('""')
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def main():
    root = ROOT
    if len(sys.argv) == 3 and sys.argv[1] == "--root":
        root = Path(sys.argv[2]).resolve()
    elif len(sys.argv) != 1:
        print("usage: python check_sources.py [--root PROJECT_DIR]")
        return 2
    files = sorted([*root.glob("*.lean"), *root.glob("Crossings/**/*.lean"), *root.glob("tests/**/*.lean")])
    if not (root / "Crossings.lean").is_file() or len(files) < 2:
        print(f"FAILED: no Lean project found at {root}")
        return 1
    problems = []
    for path in files:
        code = strip_comments_and_strings(path.read_text(encoding="utf-8-sig"))
        for label, pattern in FORBIDDEN.items():
            for match in pattern.finditer(code):
                line = code.count("\n", 0, match.start()) + 1
                problems.append(f"{path.relative_to(root).as_posix()}:{line}: {label}")
    if problems:
        print("\n".join(problems))
        print(f"FAILED: {len(problems)} occurrence(s) in {len(files)} Lean files.")
        return 1
    print(f"Scanned {len(files)} Lean files: no sorry, admit, axiom declaration, unsafe, implemented_by, extern, native_decide or skipKernelTC.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
