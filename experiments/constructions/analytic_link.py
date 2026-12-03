# Draw the three supporting contacts and their orders on an analytic link.
import json
import math
from pathlib import Path
from argparse import ArgumentParser

import numpy as np

A, B = math.sqrt(14 / 15), 1 / math.sqrt(15)
U1 = math.pi + math.atan2(3, 4)


def orbit(u, second=False):
    u = np.asarray(u)
    z = A * np.exp(1j * u)
    t = B * np.exp(2j * u)
    if second:
        z *= (1 + 3j) / 4
        t *= (-4 + 3j) / 2
    return np.stack([z.real, z.imag, t.imag], axis=-1) / (1 - t.real)[..., None]


def front(h):
    return 8 * np.sin(h / 2) ** 4


def rear(h):
    return 20 * np.sin(h / 2) ** 2 * np.sin((h - U1) / 2) ** 2


def pt(p):
    return "(%.4f,%.4f)" % tuple(p[:2])


def path(points):
    return " -- ".join(pt(p) for p in points)


parser = ArgumentParser(description="Contact orders on an analytic link.")
parser.add_argument("--output", type=Path, required=True)
P = parser.parse_args().output
P.mkdir(parents=True, exist_ok=True)
lines = []
add = lines.append


def draw(points, style):
    add(r"\draw[%s] %s;" % (style, path(points)))


def node(x, y, txt, style=""):
    add(r"\node[%s] at (%.4f,%.4f) {%s};" % (style, x, y, txt))


def disk(p, r, style):
    add(r"\path[%s] %s circle[radius=%.3fmm];" % (style, pt(p), r))


def diamond(p, r):
    x, y = p[:2]
    add(
        r"\path[fill=white,draw=blue,line width=.89pt] "
        + path([(x, y - r), (x + r, y), (x, y + r), (x - r, y)])
        + " -- cycle;"
    )


def rear_dot(p):
    disk(p, 0.89, "fill=orange,draw=white,line width=.39pt")


def trig_points(u, names=False):
    return orbit(u), orbit(u, True)


center = np.array([4 / A / (3 + 1 / B), 0.0, 0.0])
radius = math.sqrt(np.dot(center, center) - (3 - 1 / B) / (3 + 1 / B))
cb, cp, cm = orbit(0.0), orbit(0.0, True), orbit(U1, True)
points = np.array([cb, cp, cm])
angles = np.linspace(0, 2 * np.pi, 1441)
bp, rp = trig_points(angles)
f = np.asarray([front(angles), rear(angles)])


def powers(p):
    return ((p - center) ** 2).sum(axis=-1) - radius**2


for v, pol in zip([bp, rp], f):
    np.testing.assert_allclose(
        powers(v), pol * (1 + (v * v).sum(axis=-1)) / (3 + 1 / B), atol=8e-15
    )
    assert powers(v).min() > -1e-12
np.testing.assert_allclose(powers(points), 0, atol=1e-12)
np.testing.assert_allclose(rear(angles), rear(U1 - angles), atol=2e-14)
az, el = np.deg2rad([106, 69])
d = np.array([np.cos(el) * np.cos(az), np.cos(el) * np.sin(az), np.sin(el)])
ex = np.cross([0, 0, 1], d)
ex /= np.linalg.norm(ex)
ey = np.cross(d, ex)
camera = np.stack([ex, -ey, d], axis=1)
allp = np.r_[bp, rp] @ camera
scale = min(73.0 / np.ptp(allp[:, 0]), 45.0 / np.ptp(allp[:, 1]))
off = np.array([38.5, 30.5]) - scale * (allp[:, :2].max(0) + allp[:, :2].min(0)) / 2


def proj(p):
    coord = p @ camera
    xy = off + scale * coord[..., :2]
    return np.concatenate((xy, coord[..., 2, None]), axis=-1)


sc = proj(center)
sb, sr = proj(bp), proj(rp)
tb, tp, tm = proj(points)

e1 = np.array([1.0, 0.0, 0.0])
e2 = np.array([0.0, math.sqrt(14), 2]) / math.sqrt(18)
gc = center + radius * (np.cos(angles)[:, None] * e1 + np.sin(angles)[:, None] * e2)
for p in points:
    assert abs(2 * p[1] - math.sqrt(14) * p[2]) < 1e-12
np.testing.assert_allclose(np.linalg.norm(gc - center, axis=1), radius, atol=1e-12)
gc = proj(gc)
add(r"""% Contact orders on an analytic link.
\documentclass{article}
\usepackage[paperwidth=156mm,paperheight=61mm,margin=0pt]{geometry}
\usepackage[T1]{fontenc}
\usepackage{lmodern,amsmath,tikz}
\pdfinfo{/Title (Contact orders on an analytic link)}
\pagestyle{empty}
\definecolor{ink}{HTML}{1F3039}
\definecolor{blue}{HTML}{21486B}
\definecolor{orange}{HTML}{AE501B}
\definecolor{rim}{HTML}{728994}
\definecolor{grid}{HTML}{D7DFE2}
\definecolor{glint}{HTML}{F8FBFC}
\definecolor{glow}{HTML}{DBE7EA}
\definecolor{shade}{HTML}{ADBFC6}
\pgfdeclareradialshading{shell}{\pgfpoint{-4bp}{5bp}}{color(0bp)=(glint);color(10bp)=(glow);color(23bp)=(shade);color(25bp)=(shade)}
\begin{document}
\begin{tikzpicture}[remember picture,overlay]
\begin{scope}[shift={(current page.north west)},x=1mm,y=-1mm,
 every node/.style={inner sep=0pt,outer sep=0pt,text=ink,font=\fontsize{8.7}{10}\selectfont},
 head/.style={anchor=west,font=\fontsize{10}{12}\selectfont\bfseries},
 tick/.style={font=\fontsize{8}{9}\selectfont},
 line cap=round,line join=round]""")
node(0.8, 3, r"(a)\enspace Three contacts on one sphere", "head")
node(79, 3, r"(b)\enspace How fast the gap opens", "head")


def parts(s, positive):
    mask = ((s[:-1, 2] + s[1:, 2]) / 2 >= sc[2]) == positive
    changes = np.r_[0, np.where(np.diff(mask))[0] + 1, len(mask)]
    for a, b in zip(changes, changes[1:]):
        if mask[a]:
            yield s[a : b + 1]


def components(positive):
    for s, col, width in ((sr, "orange", 1.0), (sb, "blue", 1.29)):
        for seg in parts(s, positive):
            draw(seg[::3].tolist() + [seg[-1]], f"{col},line width={width}pt")


def great(positive):
    style = (
        "rim!93!ink,line width=.60pt"
        if positive
        else "rim!62!ink,line width=.56pt,dash pattern=on 2pt off 1.35pt"
    )
    for seg in parts(gc, positive):
        draw(seg[::4].tolist() + [seg[-1]], style)


def cross2(p, q):
    return p[0] * q[1] - p[1] * q[0]


def crossings():
    out = []
    db = sb[::4]
    dr = sr[::4]
    for j, (p, p1) in enumerate(zip(db, db[1:])):
        v = p1 - p
        dx = dr[1:] - dr[:-1]
        q = dr[:-1]
        den = v[0] * dx[:, 1] - v[1] * dx[:, 0]
        valid = np.abs(den) > 1.0e-10
        den = np.where(valid, den, 1.0)
        a = ((q[:, 0] - p[0]) * dx[:, 1] - (q[:, 1] - p[1]) * dx[:, 0]) / den
        b = ((q[:, 0] - p[0]) * v[1] - (q[:, 1] - p[1]) * v[0]) / den
        for k in np.where(valid & (a >= 0) & (a < 1) & (b >= 0) & (b < 1))[0]:
            z1 = p[2] + a[k] * v[2]
            z2 = q[k, 2] + b[k] * dx[k, 2]
            if z1 > z2:
                s, j0, col, width = sb, 4 * j, "blue", 1.29
            else:
                s, j0, col, width = sr, 4 * k, "orange", 1.0
            z = max(z1, z2)
            q0 = p[:2] + a[k] * v[:2]
            ds = np.linalg.norm(s[:, :2] - q0, axis=1)
            inds = np.array([(j0 + l) % (len(s) - 1) for l in range(-33, 34)])
            use = inds[ds[inds] < 0.72]
            outer = inds[ds[inds] < 1.55]
            if len(use) > 1:
                out.append((z, s[use], s[outer], col, width))
    return out


crossings_found = crossings()


def halos(positive):
    for z, seg, outer, col, width in crossings_found:
        if (z >= sc[2]) == positive:
            draw(seg, f"white,line width={width + 1.25:.2f}pt")
            draw(outer, f"{col},line width={width}pt")


great(False)
components(False)
halos(False)
add(r"\shade[shading=shell,opacity=.57] %s circle[radius=%.3fmm];" % (pt(sc), radius * scale))
disk(sc, radius * scale, "draw=rim!86,line width=.46pt")
great(True)
components(True)
halos(True)
diamond(tb, 1.33)
rear_dot(tp)
rear_dot(tm)


for t, dx, dy, txt, col in ((tb, -2.0, -1.6, "B", "blue"),):
    node(
        t[0] + dx,
        t[1] + dy,
        "\\(" + txt + "\\)",
        "text=" + col + ",anchor=" + ("east" if txt == "B" else "center"),
    )
for label, q, end in (
    (r"$R_+$", tp, np.array([39.2, 32.0])),
    (r"$R_-$", tm, np.array([43.0, 22.35])),
):
    start = q[:2] + (end - q[:2]) / np.linalg.norm(end - q[:2]) * 1.25
    draw([start, end], "rim!90!ink,line width=.35pt")
    node(end[0] + 0.85, end[1], label, "text=orange,anchor=west")
for s, index, dx, dy, txt, col in (
    (sb, 782, 2.35, 1.3, r"\beta", "blue"),
    (sr, 415, 3.2, 1.5, r"\varrho", "orange"),
):
    node(s[index, 0] + dx, s[index, 1] + dy, "\\(" + txt + "\\)", "text=" + col)
node(17.2, 41.6, r"Supporting sphere $S_0$", "tick")
leader_start = (19.8, 39.9)
theta = np.deg2rad(128)
leader_end = (sc[0] + scale * radius * np.cos(theta), sc[1] + scale * radius * np.sin(theta))
draw([leader_start, leader_end], "rim,line width=.45pt")


xmin, xmax = 86.8, 132.8
yt, yb = 14.0, 48.7


def xx(h):
    return xmin + (math.log2(float(h)) + 4) / 3 * (xmax - xmin)


def yy(f):
    return yt + (0.23 - math.log10(float(f))) / (0.23 + 6.0) * (yb - yt)


for val, lab in [(1.0, r"1"), (1e-2, r"10^{-2}"), (1e-4, r"10^{-4}"), (1e-6, r"10^{-6}")]:
    y = yy(val)
    draw([(xmin, y), (xmax + 1.0, y)], "grid,line width=.31pt")
    node(xmin - 1.25, y, r"\(" + lab + r"\)", "tick,anchor=east")
draw([(xmin, yt), (xmin, yb), (xmax + 1.0, yb)], "ink!68,line width=.42pt")
for h in (1 / 16, 1 / 8, 1 / 4, 1 / 2):
    x = xx(h)
    draw([(x, yb), (x, yb + 1.0)], "ink!80,line width=.45pt")
    node(x, yb + 3.3, r"$1/%d$" % round(1 / h), "tick")
for fun, co, sty in (
    (front, "blue", "line width=1.29pt"),
    (rear, "orange", "line width=1.04pt,dash pattern=on 3.0pt off 1.75pt"),
):
    hs = np.geomspace(1 / 16, 1 / 2, 145)
    draw([(xx(h), yy(fun(h))) for h in hs], co + "," + sty)
    for h in (1 / 16, 1 / 2):
        p = (xx(h), yy(fun(h)))
        diamond(p, 0.78) if co == "blue" else rear_dot(p)
node(xmin, 9.2, r"Reduced sphere power $f_0$", "anchor=west")
node(xmax + 2.3, yy(rear(0.5)) - 0.25, r"$R_+,R_-$", "text=orange,anchor=west")
node(xmax + 2.3, yy(rear(0.5)) + 3.45, r"order $2$", "anchor=west,tick")
node(xmax + 2.3, yy(front(0.5)) - 0.25, r"$B$", "text=blue,anchor=west")
node(xmax + 2.3, yy(front(0.5)) + 3.45, r"order $4$", "anchor=west,tick")
node((xmin + xmax) / 2, yb + 9.2, r"Phase distance $w$ (radians)")
add(r"\end{scope}\end{tikzpicture}\null\end{document}")
(P / "analytic_link.tex").write_text("\n".join(lines) + "\n", encoding="utf8")
checks = {
    "view_direction_to_observer": d.tolist(),
    "orthographic_scale_mm": scale,
    "sphere_center": center.tolist(),
    "sphere_radius": radius,
    "projected_sphere": sc.tolist(),
    "projected_contacts_B_Rplus_Rminus": proj(points).tolist(),
    "crossings_nearer_component_count": len(crossings_found),
    "power_identity_max_sampled_error": max(
        np.max(np.abs(powers(v) - pol * (1 + (v * v).sum(axis=-1)) / (3 + 1 / B)))
        for v, pol in zip([bp, rp], f)
    ),
    "rear_reflection_max_sampled_error": float(np.max(np.abs(rear(angles) - rear(U1 - angles)))),
    "phase_interval": [1 / 16, 1 / 2],
    "leading_coefficient_samples": [float(front(1e-5) / 1e-20), float(rear(1e-5) / 1e-10)],
}
(P / "analytic_link_geometry.json").write_text(json.dumps(checks, indent=2) + "\n", encoding="utf8")
