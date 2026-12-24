#!/usr/bin/env python3
"""A separate computation for the 450-vertex graph. This one is NOT checked by Lean.

    python3 scripts/certify_450.py

Plain Python 3, no packages. Claim: whichever set S of at most 30 vertices is deleted from the 450-vertex
triangulation, some component keeps more than 225 vertices. Its diameter is 14, so two shortest paths have at most
30 vertices together, and this graph would be a smaller counterexample.

Why the three tests below are enough. Suppose S leaves only components with at most N/2 vertices. Look at the
subgraph induced by S; each component lies in one of its faces. Delete edges of that subgraph as long as every face
still holds at most N/2 of the remaining vertices. In the end any two faces that share an edge hold more than N/2
together, so no two such pairs are disjoint, and the faces form a star or a triangle. That leaves three shapes:
  cycle   one simple cycle,
  theta   three paths with common ends,
  cactus  at least two cycles that bound disjoint discs and touch in a tree-like way.
A simple cycle of length L with I vertices inside encloses 2I + L - 2 triangles, so it is enough to know which numbers
of triangles closed walks of length L can enclose. The program computes all of them, exactly.
"""
import sys

from check_graph import distances, load, triangulation
from make_lean_data import solve_flux


def enclosed_counts(adj, dist, flux, mod, top):
    """counts[L] = bit set of the numbers (modulo mod) of triangles enclosed by closed walks of length L."""
    full = (1 << mod) - 1
    steps = {v: [(u, flux[u, v]) for u in adj[v]] for v in adj}
    counts = [0] * (top + 1)
    for r in range(len(adj)):
        d = dist[r]
        reach = {r: 1}
        for length in range(1, top + 1):
            nxt = {}
            for v in adj:
                if d[v] > length or d[v] + length > top:
                    continue
                x = 0
                for u, a in steps[v]:
                    y = reach.get(u)
                    if y:
                        x |= (y << a) | (y >> (mod - a))
                if x:
                    nxt[v] = x & full
            reach = nxt
            counts[length] |= reach.get(r, 0)
    return counts


def main():
    n, faces = load("counterexample_450.txt")
    adj, _ = triangulation(n, faces)
    dist = [distances(adj, v) for v in range(n)]
    diam = max(max(d.values()) for d in dist)
    size = 2 * (diam + 1)  # two shortest paths have at most this many vertices
    w = len(faces)
    flux, _ = solve_flux(faces, [1] * w, w)
    counts = enclosed_counts(adj, dist, flux, w, size)
    areas = [[a for a in range(w + 1) if counts[length] >> (a % w) & 1] for length in range(size + 1)]
    inf = 10 ** 9
    ok = True

    # cycle: it would need |A - (n - 2)| <= 2 * size - L
    slack = min(min((abs(a - (n - 2)) for a in areas[length]), default=inf) - (2 * size - length)
                for length in range(3, size + 1))
    print(f"cycle:  every closed walk misses the halving range by at least {slack} (needs > 0)")
    ok &= slack > 0

    # theta: L1 + L2 + L3 <= 2 * size + 2 and A1 + A2 + A3 = w
    shortest = [inf] * (w + 1)
    for length in range(size, 2, -1):
        for a in areas[length]:
            shortest[a] = length
    lim = n - 2 + 2 * size
    best = inf
    for a in range(1, lim + 1):
        for b in range(a, lim + 1):
            c = w - a - b
            if c < b:
                break
            x, y, z = shortest[a], shortest[b], shortest[c]
            if x + y + z < best and a <= n + 2 * size - y - z and b <= n + 2 * size - x - z and c <= n + 2 * size - x - y:
                best = x + y + z
    print(f"theta:  total length at least {best} (needs > {2 * size + 2})")
    ok &= best > 2 * size + 2

    # cactus: sum of (L - 1) + 1 <= size, and together at least n / 2 - size vertices inside
    need = (n + 1) // 2 - size
    cost = {}
    for length in range(3, size + 1):
        for a in areas[length]:
            inside = (a - length + 2) // 2
            if 0 < inside < need:
                cost[inside] = min(cost.get(inside, inf), length - 1)
    cheapest = [0] + [inf] * need
    for x in range(1, need + 1):
        cheapest[x] = min(cheapest[max(0, x - i)] + c for i, c in cost.items())
    two = min(cheapest[need - i] + c for i, c in cost.items()) + 1
    print(f"cactus: at least {two} vertices (needs > {size})")
    ok &= two > size

    print("CERTIFIED" if ok else "FAILED")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
