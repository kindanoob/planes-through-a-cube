"""Draws the two pictures.   python tools/pictures.py   (in the main folder)"""
from math import sqrt

def section(n, a, b, T, size, name):
    """The part of the plane z = T - ax - by in the n-cube, cut into polygons, one for each cell that is cut."""
    ln = lambda v: sqrt(sum(x * x for x in v))
    e1 = (b, -a, 0); e1 = tuple(x / ln(e1) for x in e1)
    N = (a, b, 1); N = tuple(x / ln(N) for x in N)
    e2 = (N[1] * e1[2] - N[2] * e1[1], N[2] * e1[0] - N[0] * e1[2], N[0] * e1[1] - N[1] * e1[0])
    flat = lambda p: (sum(x * y for x, y in zip(p, e1)), sum(x * y for x, y in zip(p, e2)))
    def clip(poly, g):
        out = []
        for i, p in enumerate(poly):
            q = poly[i - 1]; u, v = g(q), g(p)
            if (u > 0) != (v > 0): s = u / (u - v); out.append(tuple(x + s * (y - x) for x, y in zip(q, p)))
            if v > 0: out.append(p)
        return out
    faces = []
    for i in range(n):
        for j in range(n):
            P = [(x, y, T - a * x - b * y) for x, y in ((i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1))]
            for k in range(n):
                R = clip(clip(P, lambda p: p[2] - k), lambda p: k + 1 - p[2])
                if len(R) > 2: faces.append(([flat(p) for p in R], min(i, j, k, n - 1 - i, n - 1 - j, n - 1 - k)))
    X = [x for f, _ in faces for x, _ in f]; Y = [y for f, _ in faces for _, y in f]
    s = (size - 24) / (max(X) - min(X)); H = (max(Y) - min(Y)) * s + 24
    to = lambda p: (12 + (p[0] - min(X)) * s, H - 12 - (p[1] - min(Y)) * s)
    colour = ["#f2b134", "#f7d58a", "#fdf0cf"]
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {size} {H:.0f}" width="{size}" height="{H:.0f}">', f'<rect width="{size}" height="{H:.0f}" fill="#fff"/>']
    for f, d in faces: out.append(f'<polygon points="{" ".join("%.1f,%.1f" % to(p) for p in f)}" fill="{colour[min(d, 2)]}" stroke="#5a4630" stroke-width="1.3" stroke-linejoin="round"/>')
    open(name, "w").write("\n".join(out + ["</svg>\n"])); return len(faces)

def weights(name):
    M, *w = map(int, open("weights-32.txt").read().split()); c = 8; gap = 26; layers = (0, 2, 4, 8, 15); top = max(w)
    W = 20 + len(layers) * (M * c + gap) - gap; H = M * c + 48
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="sans-serif" font-size="15">', f'<rect width="{W}" height="{H}" fill="#fff"/>']
    for q, k in enumerate(layers):
        x0 = 10 + q * (M * c + gap); out.append(f'<text x="{x0}" y="22" fill="#222">layer {k + 1} of 32</text>')
        for i in range(M):
            for j in range(M):
                v = (w[(i * M + j) * M + k] / top) ** .5
                rgb = [round(255 + (y - 255) * v) for y in (122, 46, 12)]
                out.append(f'<rect x="{x0 + i * c}" y="{32 + j * c}" width="{c}" height="{c}" fill="rgb({rgb[0]},{rgb[1]},{rgb[2]})" stroke="#ddd" stroke-width=".5"/>')
    open(name, "w").write("\n".join(out + ["</svg>\n"]))

print(section(6, .83, .71, 7.6, 560, "pictures/section.svg"), "cells of the 6-cube are cut by the plane in the picture")
weights("pictures/weights.svg")
