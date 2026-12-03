# Facet crossings on nested segments in a common Delaunay triangulation.
import csv
import hashlib
import math
from fractions import Fraction
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
CASES = ("disk", "ellipse3", "mobile5", "torus_circle", "torus_moving")
POWERS = (10, 12, 14, 16, 18, 20)
REPLICATES = tuple(range(100, 132))
FIXED = ("1/32", "1/16", "1/8", "1/4", "1/2", "1/1")
SCALED = ("1/4", "1/2", "1", "2", "4", "8")
BINS = tuple(map(str, range(8)))
GROUPS = {"fixed": FIXED, "scaled": SCALED, "bin": BINS}
DRAWS = 50_000
SEED = 37420261202


def length(case, power, group, label):
    full = 0.6 if case.startswith("torus") else math.sqrt(5) / 4
    if group == "bin":
        return full / 8
    factor = float(Fraction(label))
    if group == "scaled":
        return factor / math.sqrt(2**power)
    return factor * full


def read_queries():
    path = ROOT / "data" / "query_counts.csv"
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    assert digest == "dfd4561ac912bfe13510af9d39c447d77d5452c04323629d5ba16890d955170f"
    data = {}
    with path.open(encoding="utf-8", newline="") as file:
        for row in csv.DictReader(file):
            case, power, rep = row["case"], int(row["k"]), int(row["rep"])
            group, label = row["kind"], row["label"]
            key = (case, power, rep, group, label)
            assert case in CASES and power in POWERS and rep in REPLICATES
            assert label in GROUPS[group] and key not in data
            nominal = length(case, power, group, label)
            assert row["wholly_internal"] == "True"
            for field in ("covered_length", "length"):
                assert math.isclose(float(row[field]), nominal, rel_tol=3e-15)
            facets = int(row["facets"])
            assert facets >= 0
            if group == "bin":
                assert row["cells"] == ""
            else:
                assert int(row["cells"]) == facets + 1
            data[key] = facets
    assert len(data) == len(CASES) * len(POWERS) * len(REPLICATES) * 20
    for case in CASES:
        for power in POWERS:
            for rep in REPLICATES:
                def values(group):
                    return [data[case, power, rep, group, lab] for lab in GROUPS[group]]
                assert values("fixed") == sorted(values("fixed"))
                assert values("scaled") == sorted(values("scaled"))
                assert values("fixed")[-1] == sum(values("bin"))
    return data


def write_csv(name, fields, rows):
    with (ROOT / name).open("w", newline="", encoding="utf-8") as file:
        writer = csv.writer(file, lineterminator="\n")
        writer.writerow(fields.split())
        writer.writerows(rows)


def summarize():
    data = read_queries()
    means, contrasts = [], []
    for power in POWERS:
        for case in CASES:
            counts = {}
            for group, labels in GROUPS.items():
                for label in labels:
                    lengths = length(case, power, group, label)
                    f = np.array([data[case, power, i, group, label] for i in REPLICATES], dtype=np.int64)
                    sums = int(f.sum())
                    means.append((case, power, group, label, lengths, len(f), int((f == 0).sum()), sums, sums / len(f)))
                    if group == "fixed":
                        counts[label] = f
            batch = "torus" if case.startswith("torus") else case
            child_seed = np.random.SeedSequence([SEED, power, ("disk", "ellipse3", "mobile5", "torus").index(batch)])
            rng = np.random.Generator(np.random.PCG64(child_seed))
            weights = rng.multinomial(len(REPLICATES), np.ones(len(REPLICATES)) / len(REPLICATES), DRAWS)
            whole = counts["1/1"]
            boot_full = weights @ whole
            good = boot_full > 0
            for label in FIXED[:-1]:
                fraction = float(Fraction(label))
                part = counts[label]
                ratio = part.sum() / whole.sum()
                boot = (weights @ part)[good] / boot_full[good]
                low, high = np.quantile(boot, [.025, .975], method="linear")
                contrasts.append((case, power, label, len(part), part.mean(), whole.mean(), ratio,
                                  ratio / fraction - 1, low, high, int((~good).sum())))
    write_csv("query_means.csv", "case log2_n kind label length clouds zero_facets total_facets mean_facets", means)
    write_csv("paired_ratios.csv", "case log2_n fraction clouds mean_short_facets mean_full_facets ratio_of_means relative_to_proportional_minus_one ci95_low ci95_high undefined_draws", contrasts)
    return means, contrasts


if __name__ == "__main__":
    summarize()

