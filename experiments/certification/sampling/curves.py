# Arclength sampling on the two-component real-analytic link in three dimensions.
import math

import numpy as np


def link(component, t):
    a, b = math.sqrt(14 / 15), 1 / math.sqrt(15)
    z1 = a * np.exp(1j * t) * np.where(component == 0, 1, (1 + 3j) / 4)
    z2 = b * np.exp(2j * t) * np.where(component == 0, 1, (-4 + 3j) / 2)
    xyz = np.column_stack([z1.real, z1.imag, z2.imag])
    denominator = 1 - z2.real
    speed = np.sqrt(abs(z1) ** 2 + 4 * abs(z2) ** 2) / denominator
    return xyz / denominator[:, None], speed


LINK_BOUND = max(
    math.sqrt(14 / 15 + 4 / 15) / (1 - 1 / math.sqrt(15)),
    math.sqrt(10 / 16 * 14 / 15 + 25 / 15) / (1 - 2.5 / math.sqrt(15)),
)


def samples(n, seed):
    rng = np.random.default_rng(seed)
    chunks = []
    count = 0
    while count < n:
        t = rng.uniform(0, math.tau, 4096)
        component = rng.integers(0, 2, len(t))
        xyz, speed = link(component, t)
        assert np.all((speed > 0) & (speed <= LINK_BOUND * (1 + 1e-14)))
        accepted = xyz[LINK_BOUND * rng.random(len(t)) < speed][:n-count]
        chunks.append(accepted)
        count += len(accepted)
    return np.concatenate(chunks)
