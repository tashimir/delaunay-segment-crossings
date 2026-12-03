# Regenerate archived coordinate arrays for exact Delaunay trajectory verification.
import argparse
import hashlib
import os
from pathlib import Path

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np

from length_rows import CASES
from replay import load_record
from sampling import curves, five, nine, simplex_components, surfaces, ten, torus


def coordinates(group, record):
    n, seed = 2 ** int(record["k"]), int(record["seed"])
    if group == "length":
        family, d, delta, _, _, _ = CASES[record["case"]]
        if family == "torus":
            return torus.torus(n, seed)
    else:
        family = record["family"]
        d, delta = int(record["d"]), int(record["delta"])
    if family == "link":
        return curves.samples(n, seed)
    if family == "ball":
        if d == 9:
            return nine.ball9(n, seed)
        if d == 10:
            return ten.ball10(n, seed)
        return surfaces.sample_ball(d, n, seed)
    if family in ("quadratic", "ellipse"):
        return surfaces.sample_cloud("quadratic", delta, d, n, seed)
    if family == "four_contacts":
        return surfaces.sample_four(d, n, seed)
    if family == "regular5":
        return five.sample(delta, d, n, seed)
    if family == "regular5hi":
        return (nine if d == 9 else ten).sample(delta, d, n, seed)
    if family == "regularM":
        return simplex_components.sample(delta, d, n, seed)
    raise ValueError(family)


def main():
    parser = argparse.ArgumentParser(description='Regenerate archived coordinate arrays for exact Delaunay trajectory verification.')
    parser.add_argument("group", choices=("size", "length", "high"))
    parser.add_argument("key")
    parser.add_argument("output", type=Path)
    a = parser.parse_args()
    record = load_record(a.group, a.key)
    result = np.ascontiguousarray(coordinates(a.group, record), dtype="<f8")
    checksum = hashlib.sha256(result.tobytes()).hexdigest()
    if checksum != record["coordinate_sha256"]:
        raise ValueError(f"coordinate hash differs: produced {checksum}, archived {record['coordinate_sha256']}")
    np.save(a.output, result)
    print(f"{result.shape[0]} sites in dimension {result.shape[1]}, SHA-256 {checksum}")


if __name__ == "__main__":
    main()

