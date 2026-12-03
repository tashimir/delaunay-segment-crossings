# Draw the two Delaunay walks in an ellipsoidal slab.
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
import json
import math

import numpy as np
from scipy.spatial import Delaunay, ConvexHull

from ellipsoid_geometry import AXES, N, SLAB, A, B, MID, SCREEN, VIEW, xyz, certify, param_interval

SEEDS = (541686, 559553)
SCALE = 25.5
THETA = np.deg2rad(4.5)
ROLL = np.array([[np.cos(THETA), -np.sin(THETA)], [np.sin(THETA), np.cos(THETA)]])
P = ROLL @ SCREEN
COLORS = {
    "ink": "20363E",
    "textsoft": "425A61",
    "site": "12515B",
    "siteneutral": "52767A",
    "shellink": "517C82",
    "shell": "BFD7D8",
    "pale": "E1EFF0",
    "ivory": "FEF7E8",
    "gold": "BD7529",
    "golddeep": "854419",
    "saffron": "E9AB56",
    "ochre": "C47B32",
    "honey": "FBD583",
    "query": "61234D",
    "mesh": "718987",
    "rule": "B4C9CA",
    "wall": "548C94",
    "paleshell": "F3F8F7",
    "deepshell": "648E95",
    "brownshade": "93531E",
    "queryinside": "501638",
}


def lat(z, t):
    r = np.sqrt(1 - (z / AXES[2]) ** 2)
    return np.array([AXES[0] * r * np.cos(t), AXES[1] * r * np.sin(t), z])


def horizon(z):

    u, w = VIEW[:2] / AXES[:2]
    phi = math.atan2(w, u)
    r = math.sqrt(1 - (z / AXES[2]) ** 2)
    alpha = math.acos(np.clip(-z * VIEW[2] / (r * AXES[2] ** 2 * math.hypot(u, w)), -1, 1))
    return phi - alpha, phi + alpha


def arc(z, front):
    a, b = horizon(z)
    if not front:
        a, b = b, a + 2 * math.pi
    return [lat(z, t) for t in np.linspace(a, b, 77)]


def contour(front):
    j, k = (1, 0) if front else (0, 1)
    side1 = [lat(z, horizon(z)[j]) for z in np.linspace(SLAB, -SLAB, 28)]
    side2 = [lat(z, horizon(z)[k]) for z in np.linspace(-SLAB, SLAB, 28)]
    return [*arc(SLAB, front), *side1, *reversed(arc(-SLAB, front)), *side2]


def xyz_normal(p):
    return p / AXES**2


def sample_color(p):
    depth = np.clip((p @ VIEW + 1.2) / 2.4, 0, 1)
    return f"site!{42 + depth * 54:.1f}!white"


def cxy(p):
    return "(%.4f,%.4f)" % tuple(p)


class Drawing:
    def __init__(self):
        self.lines = [
            "% Delaunay walks in an ellipsoidal slab.",
            r"\documentclass[tikz,border=0pt]{standalone}",
            r"\usepackage[T1]{fontenc}",
            r"\usepackage{lmodern,amsmath}",
            r"\pdfinfo{/Title (Delaunay walks in an ellipsoidal slab)}",
        ]
        for name, code in COLORS.items():
            self.lines.append(rf"\definecolor{{{name}}}{{HTML}}{{{code}}}")
        self.lines.extend(
            [
                r"\begin{document}",
                r"\begin{tikzpicture}[x=1mm,y=1mm,line join=round,line cap=round,outer sep=0,inner sep=0]",
                r"\path[use as bounding box] (0,0) rectangle (156,72);",
            ]
        )
        self.center = np.zeros(2)

    def proj(self, p):
        return self.center + SCALE * (P @ p)

    def path(self, pts, style, close=False):
        xy = " -- ".join(cxy(p) for p in pts)
        self.lines.append(r"\path[" + style + "] " + xy + (" -- cycle;" if close else ";"))

    def path3(self, pts, style, close=False):
        self.path([self.proj(p) for p in pts], style, close)

    def line(self, pts, style):
        self.path(pts, "draw=" + style)

    def line3(self, pts, style):
        self.line([self.proj(p) for p in pts], style)

    def disc(self, p, r, style):
        self.lines.append(rf"\path[{style}] {cxy(p)} circle[radius={r:.3f}mm];")

    def node(self, x, y, label, size=9, bold=False, color="ink", anchor="west", extra=""):
        weight = r"\bfseries" if bold else ""
        self.lines.append(
            rf"\node[anchor={anchor},text={color},font=\sffamily\fontsize{{{size}}}{{{size + 1}}}\selectfont{weight}{extra}] at {cxy((x, y))} {{{label}}};"
        )

    def shell(self, front):
        zvals = list(np.linspace(-SLAB, SLAB, 43))
        if not front:
            bottom = [lat(-SLAB, t) for t in np.linspace(0, 2 * np.pi, 121)]
            self.path3(
                bottom, "shade,top color=white,bottom color=paleshell,shading angle=10", True
            )
            self.path3(
                contour(False),
                "shade,top color=paleshell!56,bottom color=shell!43,shading angle=3",
                True,
            )
        else:
            opacity = 0.26 if self.surface else 0.18
            self.path3(
                contour(True),
                f"shade,left color=deepshell!75,right color=wall!63,middle color=paleshell,opacity={opacity}",
                True,
            )
            top = [lat(SLAB, t) for t in np.linspace(0, 2 * np.pi, 121)]
            self.path3(top, "shade,left color=white,right color=paleshell!20,opacity=.10", True)
        levels = [-0.28, 0.0, 0.28] if self.surface else [0.0]
        for z in levels:
            ink = (
                "shellink!51,line width=.30pt,opacity=.76"
                if front
                else "shellink!39,line width=.24pt,opacity=.58"
            )
            self.line3(
                arc(z, front), ink if self.surface else "shellink!33,line width=.24pt,opacity=.36"
            )
        for t in np.arange(0.07, 2 * np.pi, np.pi / (6 if self.surface else 4)):
            run = []
            for z in zvals:
                v = lat(z, t)
                if (xyz_normal(v) @ VIEW >= 0) == front:
                    run.append(v)
                elif run:
                    if len(run) > 1:
                        self.line3(run, self.meridian_ink(front))
                    run = []
            if len(run) > 1:
                self.line3(run, self.meridian_ink(front))
        for z in [-SLAB, SLAB]:
            dashed = ",dash pattern=on 1.1pt off 1.45pt" if not front and z < 0 else ""
            if front:
                ink = "shellink!94,line width=.80pt" if z < 0 else "shellink!65,line width=.51pt"
            else:
                ink = "shellink!56,line width=.42pt"
            self.line3(arc(z, front), ink + dashed)
        if front:
            for j in (0, 1):
                self.line3([lat(z, horizon(z)[j]) for z in zvals], "shellink!86,line width=.67pt")

    def meridian_ink(self, front):
        if not self.surface:
            return "shellink!32,line width=.24pt,opacity=.39"
        return (
            "shellink!54,line width=.30pt,opacity=.73"
            if front
            else "shellink!39,line width=.24pt,opacity=.58"
        )

    def site(self, p, surface, central=False):
        xy = self.proj(p)
        near = xyz_normal(p) @ VIEW > 0
        color = sample_color(p)
        if surface and near:
            color = "site!95"
        if surface and not near:
            color = "site!63!white"
        if central:
            self.disc(xy, 0.93, "draw=white,line width=.78pt,fill=golddeep")
            self.disc(xy, 0.35, "fill=ivory")
        elif surface:
            normal = xyz_normal(p)
            normal /= np.linalg.norm(normal)
            projector = P @ normal
            projected_length = np.linalg.norm(projector)
            direction = (
                projector / projected_length if projected_length > 1e-6 else np.array([1.0, 0.0])
            )
            perp = np.array([-direction[1], direction[0]])
            major = 0.95 if near else 0.84
            minor = max(0.25, major * abs(normal @ VIEW))
            outline = [
                xy + minor * np.cos(t) * direction + major * np.sin(t) * perp
                for t in np.linspace(0, 2 * np.pi, 25)
            ]
            if near:
                self.path(outline, "fill=site,draw=white,line width=.61pt", True)
            else:
                self.path(outline, "fill=white,draw=siteneutral!80,line width=.49pt", True)
        else:
            depth = np.clip((p @ VIEW + 1.2) / 2.4, 0, 1)
            rad = 0.48 + 0.27 * depth
            self.disc(xy, rad, "draw=white,line width=.34pt,fill=" + color)
            self.disc(xy + np.array([-0.22, 0.23]) * rad, rad * 0.23, "fill=white,opacity=.52")

    def midpoint(self, xy, r=0.90):
        self.path(
            [xy + [0.0, r], xy + [r, 0.0], xy + [0.0, -r], xy + [-r, 0.0]],
            "fill=query,draw=white,line width=.53pt",
            True,
        )

    def endpoint(self, p):
        self.disc(self.proj(p), 0.72, "fill=white,draw=query,line width=.77pt")


def tet_planes(v):
    faces = []
    for opposite in range(4):
        ids = [i for i in range(4) if i != opposite]
        p, q, r = v[ids]
        n = np.cross(q - p, r - p)
        if n @ (v[opposite] - p) > 0:
            n = -n
        n /= np.linalg.norm(n)
        faces.append((ids, p, n))
    return faces


def depth_class(point, planes):
    lo, hi = -np.inf, np.inf
    for _, a, n in planes:
        den = n @ VIEW
        position = n @ (point - a)
        if abs(den) < 1e-11:
            if position > 1e-10:
                return 0
            continue
        if den > 0:
            hi = min(hi, -position / den)
        else:
            lo = max(lo, -position / den)
    if hi < lo - 1e-9:
        return 0
    if lo > 1e-8:
        return 0
    if hi < -1e-8:
        return 2
    return 1


def projected_clearances(sites, central, neighbor, surface):

    midpoint = P @ MID
    distances = []
    for cell in [central, *neighbor]:
        v = sites[cell] @ P.T
        for a, b in combinations(v, 2):
            direction = b - a
            t = np.clip((midpoint - a) @ direction / (direction @ direction), 0.0, 1.0)
            distances.append(SCALE * np.linalg.norm(midpoint - a - t * direction))
    visible = sites[np.abs(sites[:, 2]) <= SLAB] @ P.T
    selected = np.abs(sites[:, 2]) <= SLAB
    selected[central] = False
    if surface:
        selected &= ((sites / AXES**2) @ VIEW) > 0
    else:
        selected &= (sites @ VIEW) > -0.07
    first = sites[selected] @ P.T

    def clear(strokes):
        clearance = np.full(len(first), np.inf)
        for a, b in strokes:
            e = b - a
            u = np.clip((first - a) @ e / (e @ e), 0, 1)
            clearance = np.minimum(clearance, np.linalg.norm(first - a - u[:, None] * e, axis=1))
        return float(SCALE * min(clearance))

    central_projection = sites[central] @ P.T
    return dict(
        midpoint_to_nearest_cell_edge_mm=float(min(distances)),
        midpoint_symbol_radius_mm=0.90,
        independent_foreground_site_to_central_edge_mm=clear(combinations(central_projection, 2)),
        independent_foreground_site_to_query_mm=clear([(P @ A, P @ B)]),
        foreground_convention=(
            "positive outward-normal dot camera direction"
            if surface
            else "depth greater than -0.07 along camera direction"
        ),
        landmark_to_nearest_site_mm={
            name: float(SCALE * np.min(np.linalg.norm(visible - P @ p, axis=1)))
            for name, p in [("a", A), ("b", B), ("midpoint", MID)]
        },
    )


def segment_cuts(p, q, v, planes):

    cuts = [0.0, 1.0]
    delta = q - p
    for _, a, n in planes:
        if abs(n @ delta) > 1e-11:
            cuts.append((n @ (a - p)) / (n @ delta))
    pp = P @ p
    dd = P @ delta
    for i, j in combinations(range(4), 2):
        u = P @ v[i]
        e = P @ (v[j] - v[i])
        matrix = np.column_stack((dd, -e))
        if abs(np.linalg.det(matrix)) > 1e-10:
            t, w = np.linalg.solve(matrix, u - pp)
            if 0 <= w <= 1:
                cuts.append(t)
    return np.unique(np.round([c for c in cuts if 0 <= c <= 1], 11))


def paint_geometry(d, sites, vertices, neighbor_cells, surface, query_interval):
    v = sites[vertices]
    planes = tet_planes(v)
    stages = [[], [], []]

    def enqueue(point, draw):
        stages[depth_class(point, planes)].append((float(point @ VIEW), draw))

    def segment(p, q, draw):
        cuts = segment_cuts(p, q, v, planes)
        for a, b in zip(cuts, cuts[1:]):
            p0 = p + a * (q - p)
            p1 = p + b * (q - p)
            enqueue((p0 + p1) / 2, lambda p0=p0, p1=p1: draw(p0, p1))

    def query(p, q):

        near = float(np.clip(((p + q) @ VIEW / 2 + 1.0) / 2, 0.0, 1.0))
        d.line3([p, q], f"query!{94 + 6 * near:.1f}!white,line width=.81pt")

    def mesh(p, q, hidden):
        d.line3(
            [p, q],
            "mesh!87,line width=.69pt" + (",dash pattern=on 1.3pt off 1.15pt" if hidden else ""),
        )

    edges = set()
    for c in neighbor_cells:
        nfaces = tet_planes(sites[c])
        for i, j in combinations(c, 2):
            edge = tuple(sorted((i, j)))
            if edge in edges or (i in vertices and j in vertices):
                continue
            hidden = not any(n @ VIEW > 0 for ids, _, n in nfaces if i in c[ids] and j in c[ids])
            edges.add(edge)
            segment(sites[i], sites[j], lambda a, b, hidden=hidden: mesh(a, b, hidden))
    segment(A, B, query)
    for p in (A, B):
        enqueue(p, lambda p=p: d.endpoint(p))
    mask = abs(sites[:, 2]) <= SLAB
    for i, p in enumerate(sites):
        if not mask[i] or i in vertices:
            continue
        if not surface:
            enqueue(p, lambda p=p: d.site(p, False))
        elif xyz_normal(p) @ VIEW < 0:
            d.site(p, True)

    def draw_stage(j):
        for _, f in sorted(stages[j], key=lambda t: t[0]):
            f()

    face_id = [float(n @ VIEW) > 0 for _, _, n in planes]

    def draw_faces(front):
        lighting = np.array([-0.45, -0.40, 0.80])
        lit = sorted(
            [n @ lighting for j, (_, _, n) in enumerate(planes) if face_id[j]], reverse=True
        )
        for j, (ids, _, n) in enumerate(planes):
            if face_id[j] != front:
                continue
            if front:
                light = n @ lighting
                if light >= lit[0] - 1e-9:
                    if surface:
                        style = "fill=honey,fill opacity=.55"
                    else:
                        style = "shade,top color=honey!92!ivory,bottom color=saffron!84!ochre,shading angle=12,opacity=.73"
                elif light <= lit[-1] + 1e-9:
                    style = "fill=brownshade,fill opacity=.53"
                else:
                    style = "fill=saffron,fill opacity=.62"
            else:
                style = "fill=saffron,fill opacity=.16"
            d.path3(v[ids], style, True)

    def draw_edges(front):
        for i, j in combinations(range(4), 2):
            on_front = any(face_id[x] for x in range(4) if x not in (i, j))
            if on_front != front:
                continue
            d.line3(
                [v[i], v[j]],
                "golddeep,line width=1.00pt"
                if front
                else "golddeep!83,line width=.78pt,dash pattern=on 1.85pt off 1.15pt",
            )

    draw_stage(0)
    draw_faces(False)
    draw_edges(False)
    draw_stage(1)
    draw_faces(True)
    draw_edges(True)
    draw_stage(2)

    entry, leave = query_interval
    inside = [A + t * (B - A) for t in [entry, leave]]
    d.line3(inside, "queryinside,line width=2.70pt,line cap=butt")
    for p in v:
        if not surface or xyz_normal(p) @ VIEW <= 0:
            d.site(p, surface, True)
    d.shell(True)
    if surface:
        for i, p in sorted(enumerate(sites), key=lambda ip: ip[1] @ VIEW):
            if mask[i] and xyz_normal(p) @ VIEW > 0:
                d.site(p, True, i in vertices)
    d.midpoint(d.proj(MID))
    for p, label, off in [(A, "a", (-1.15, 1.95)), (B, "b", (1.15, 2.15))]:
        x, y = d.proj(p) + off
        d.node(
            x,
            y,
            "$" + label + "$",
            8.7,
            color="query",
            anchor="center",
            extra=",fill=white,fill opacity=.70,text opacity=1,inner sep=.22mm",
        )


def draw(out):
    out.mkdir(parents=True, exist_ok=True)
    d = Drawing()
    checks = []
    for i, seed in enumerate(SEEDS):
        surface = bool(i)
        sites = xyz(seed, surface)
        dt = Delaunay(sites)
        central = int(dt.find_simplex(MID))
        h = dt.simplices[central]
        scored = []
        hull = ConvexHull(sites[h] @ P.T)
        start, stop = param_interval(dt, central)
        for j in dt.neighbors[central]:
            if j < 0:
                continue
            lo, hi = param_interval(dt, j)
            consecutive = abs(hi - start) < 1e-10 or abs(lo - stop) < 1e-10
            if (
                consecutive
                and hi - lo > 0.01
                and max(abs(sites[dt.simplices[j], 2])) < SLAB - 0.008
            ):
                indices = dt.simplices[j]
                extra = next(iter(set(indices) - set(h)))
                distance = max(hull.equations[:, :2] @ (P @ sites[extra]) + hull.equations[:, 2])
                scored.append((distance, indices))
        neighbor = [max(scored, key=lambda pair: pair[0])[1]]
        test = certify(sites, h)
        assert test["midpoint_strictly_inside"]
        other = [certify(sites, c) for c in neighbor]
        assert len(neighbor) <= 2
        assert all(len(set(h) & set(c)) == 3 for c in neighbor)
        assert all(
            test["exact_query_interval"][0] == c["exact_query_interval"][1]
            or test["exact_query_interval"][1] == c["exact_query_interval"][0]
            for c in other
        )
        levels = np.sum((sites / AXES) ** 2, axis=1)
        if surface:
            assert np.max(abs(levels - 1.0)) < 1e-13
        else:
            assert np.max(levels) < 1.0
        checks.append(
            dict(
                model=["volume", "boundary"][i],
                seed=seed,
                total=N,
                visible_sites=int(np.sum(abs(sites[:, 2]) <= SLAB)),
                central=test,
                neighbors=other,
                projected_clearances=projected_clearances(sites, h, neighbor, surface),
                maximum_ellipsoid_residual=(float(np.max(abs(levels - 1))) if surface else None),
            )
        )
        left = 2.0 + 79 * i
        d.center = np.array([38.6 + 79 * i, 41.25])
        d.surface = surface
        d.node(
            left,
            68.7,
            ["(a) Sites inside the slab", "(b) Sites on the curved wall"][i],
            10.4,
            bold=True,
        )
        d.shell(False)
        paint_geometry(d, sites, h, neighbor, surface, test["open_query_interval"])
        d.node(left, 14.9, ["3D volume", "2D surface"][i], 9.3, bold=True)
        d.node(
            left + 18.7,
            14.9,
            [r"Spacing of order $n^{-1/3}$", r"Spacing of order $n^{-1/2}$"][i],
            9.2,
        )
    d.line([(2.0, 10.2), (154.0, 10.2)], "rule,line width=.46pt")
    d.line([(2.0, 5.2), (10.3, 5.7)], "query,line width=.81pt")
    d.line([(4.25, 5.34), (8.1, 5.57)], "queryinside,line width=2.70pt,line cap=butt")
    d.midpoint(np.array([6.17, 5.45]), 0.88)
    d.node(12.25, 7.1, r"Query $[a,b]$ and midpoint", 8.35)
    d.node(12.25, 3.05, "Thick stroke inside the cell", 7.85, color="textsoft")
    tet = np.array([[53.0, 4.18], [55.65, 7.28], [57.5, 4.95], [55.4, 3.58]])
    d.path(tet[[0, 1, 3]], "fill=honey!82,draw=golddeep,line width=.56pt", True)
    d.path(tet[[1, 2, 3]], "fill=ochre!72,draw=golddeep,line width=.56pt", True)
    d.line(tet[[0, 2]], "golddeep!58,line width=.39pt,dash pattern=on .6pt off .7pt")
    for v in tet:
        d.disc(v, 0.35, "fill=ivory,draw=golddeep,line width=.42pt")
    d.node(59.45, 7.1, "Cell containing the midpoint", 8.35)
    d.node(59.45, 3.05, "Four rings mark its vertices", 7.85, color="textsoft")
    wire = tet + np.array([63.0, 0.0])
    d.line(wire[[0, 2]], "mesh!84,line width=.47pt,dash pattern=on .65pt off .70pt")
    for i, j in combinations(range(4), 2):
        if (i, j) != (0, 2):
            d.line(wire[[i, j]], "mesh,line width=.61pt")
    for v in wire:
        d.disc(v, 0.27, "fill=white,draw=mesh,line width=.40pt")
    d.node(123.0, 7.1, "Adjacent cell", 8.35)
    d.node(123.0, 3.05, "Shares a triangular face", 7.85, color="textsoft")
    d.lines.extend([r"\end{tikzpicture}", r"\end{document}"])
    (out / "ellipsoidal_slab.tex").write_text("\n".join(d.lines) + "\n", encoding="utf-8")
    record = dict(
        semiaxes=AXES.tolist(),
        slab_half_width=SLAB,
        endpoints=[A.tolist(), B.tolist()],
        samples=checks,
        projection_rows=P.tolist(),
        towards_viewer=VIEW.tolist(),
        arithmetic="Empty circumballs and positive query intervals use exact binary-rational arithmetic on the realized floating-point samples. All four vertices of every illustrated cell lie strictly within the slab.",
        sampling="80 independent uniform sites per full ellipsoid. Boundary points use surface-Jacobian rejection on the sphere. Only sites in the central slab are plotted. Its planar cut faces carry no boundary sites.",
    )
    (out / "ellipsoidal_slab_geometry.json").write_text(
        json.dumps(record, indent=2) + "\n", encoding="utf-8"
    )


if __name__ == "__main__":
    parser = ArgumentParser(description="Delaunay walks in an ellipsoidal slab.")
    parser.add_argument("--output", type=Path, required=True)
    draw(parser.parse_args().output)
