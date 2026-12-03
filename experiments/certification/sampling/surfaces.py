# Quadratic surfaces, the ball and the four-component family.
import math
import numpy as np
SIZES = {"quadratic": {(2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)}, "quartic": {(2, 4), (2, 5)}}

def parameters(profile, delta, d):
    if profile == "quadratic" and d == 8 and 4 <= delta <= 7:
        return d - delta - 1, 0
    if not (profile == "quadratic" and 2 <= delta < d <= min(7,2*delta+1)) and (delta, d) not in SIZES.get(profile, set()):
        raise ValueError(f"Unsupported geometry {(profile, delta, d)}")
    return d - delta - 1, int(profile == "quartic")

def envelope(profile, delta, d):
    m, kappa = parameters(profile, delta, d)

    return (1.07 if kappa else 1.0) * (5.0 if m else 4.0) ** (delta / 2)

def surface_and_weight(unit, profile, delta, d):

    m, kappa = parameters(profile, delta, d)
    b = np.sum(unit[:, 1:] ** 2, axis=1)
    r2 = 2.0 / (1.0 + np.sqrt(1.0 + 2.0 * kappa * b * b))
    r = np.sqrt(r2)
    x = r * unit[:, 0]
    u = r[:, None] * unit[:, 1:]
    rho = r2 * b
    h = 1.0 + kappa * rho
    points = np.empty((len(unit), d), dtype=np.float64)
    points[:, 0] = x
    points[:, 1 : 1 + delta] = 2.0 * u
    if m == 0:
        p2 = np.zeros_like(x)
    elif m == 1:
        projection = (2.0 * u[:, 0] + u[:, 1]) / math.sqrt(5.0)
        points[:, -1] = x * projection
        p2 = projection * projection
    else:
        projected = u[:, :m]
        points[:, 1 + delta :] = x[:, None] * projected
        p2 = rho if m == delta else np.sum(projected * projected, axis=1)

    beta = 4.0 + x * x
    schur = 1.0 + 4.0 * p2 / beta
    det_metric = 4.0 ** (delta - m) * beta**m * schur
    dual_normal2 = (
        h * h * (p2 / beta + (rho - p2) / 4.0)
        + (x * (1.0 - h * p2 / beta)) ** 2 / schur
    )
    weight = r ** (delta + 1) * np.sqrt(det_metric * dual_normal2) / (x * x + h * rho)
    return points, weight

def sample_cloud(profile, delta, d, n, seed):

    if isinstance(n, bool) or not isinstance(n, (int, np.integer)) or n < 1:
        raise ValueError("Positive integer number of sites required")
    upper = envelope(profile, delta, d)
    rng = np.random.Generator(np.random.PCG64(seed))
    points = np.empty((n, d), dtype=np.float64)
    pos = 0
    batch = min(8192, max(256, n))
    while pos < n:
        normals = rng.standard_normal((batch, delta + 1))
        lengths = np.sqrt(np.sum(normals * normals, axis=1))
        if not np.all(np.isfinite(lengths) & (lengths > 0)):
            raise ArithmeticError("Nonregular spherical proposal")
        image, weights = surface_and_weight(
            normals / lengths[:, None], profile, delta, d
        )
        if not np.all(
            np.isfinite(weights) & (weights > 0) & (weights <= upper * (1 + 2e-14))
        ):
            raise ArithmeticError("Area envelope violation")
        accepted = image[upper * rng.random(batch) < weights]
        count = min(len(accepted), n - pos)
        points[pos : pos + count] = accepted[:count]
        pos += count
    return points
def sample_four(d,n,seed):
    A=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])/math.sqrt(3)
    p=sample_cloud('quadratic',2,d-2,n,seed)
    rng=np.random.default_rng(seed ^ 0xABCD58312EF90134)
    dirs=A[rng.integers(0,4,size=n)]
    out=np.empty((n,d))
    bands=(4+p[:,0,None])*dirs
    out[:,0]=bands[:,0]; out[:,1:3]=p[:,1:3]; out[:,3:5]=bands[:,1:]
    out[:,5:]=p[:,3:]*np.sign(dirs[:,0,None])
    return out

def sample_ball(d,n,seed):
    rng=np.random.default_rng(seed)
    p=rng.standard_normal((n,d))
    p *= (rng.random(n)**(1/d)/np.linalg.norm(p,axis=1))[:,None]
    return p
