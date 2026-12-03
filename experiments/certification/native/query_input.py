# Exact rational endpoints and binary64 sites for a full-triangulation walk.
import argparse
import json
from pathlib import Path

import numpy as np


def main():
    parser = argparse.ArgumentParser(description='Exact rational endpoints and binary64 sites for a full-triangulation walk.')
    parser.add_argument("points", type=Path)
    parser.add_argument("endpoints", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    points = np.load(args.points, allow_pickle=False)
    a, b = json.loads(args.endpoints.read_text())
    n, d = points.shape
    if d != len(a) or d != len(b):
        raise ValueError("inconsistent dimension")
    with args.output.open("w", encoding="ascii", newline="\n") as f:
        print(d, n, 1, file=f)
        np.savetxt(f, points, fmt="%.17g")
        print("center", *a, *b, file=f)


if __name__ == "__main__":
    main()

