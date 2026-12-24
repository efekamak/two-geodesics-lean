#!/usr/bin/env python3
"""Check the graph files, and check that the Lean data describes the same graph.

    python3 scripts/check_graph.py

Plain Python 3, no packages. It checks that
  1. each file in data/ is a simple connected triangulation of the sphere,
  2. the 1346-vertex graph is the 450-vertex graph plus one new vertex inside every triangle,
  3. the longest distances are the ones the proof uses,
  4. TwoGeodesics/Data.lean encodes exactly the triangles of data/counterexample_1346.txt.
It does not check the theorem itself. Lean does that.
"""
import collections
import os
import re

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")


def load(name):
    """File format: the number of vertices, then one triangle (three vertices) per line."""
    with open(os.path.join(ROOT, "data", name)) as f:
        x = [int(t) for t in f.read().split()]
    assert len(x) % 3 == 1
    return x[0], [tuple(x[i:i + 3]) for i in range(1, len(x), 3)]


def triangulation(n, faces):
    """Assert that the triangles glue to one sphere, and return the adjacency lists."""
    third = {}
    for a, b, c in faces:
        for u, v, w in ((a, b, c), (b, c, a), (c, a, b)):
            assert u != v and (u, v) not in third, "a directed edge is used twice"
            third[u, v] = w
    assert all((v, u) in third for u, v in third), "an edge lies on one triangle only"
    adj = collections.defaultdict(list)
    for u, v in third:
        adj[u].append(v)
    assert sorted(adj) == list(range(n))
    for u in range(n):  # the triangles round u form a single cycle, so the surface is closed at u
        start = v = adj[u][0]
        steps = 0
        while True:
            v = third[u, v]
            steps += 1
            if v == start:
                break
        assert steps == len(adj[u])
    assert min(distances(adj, 0).get(v, -1) for v in range(n)) >= 0, "not connected"
    edges = len(third) // 2
    assert n - edges + len(faces) == 2, "not a sphere"
    return adj, edges


def distances(adj, s):
    d = {s: 0}
    queue = [s]
    for u in queue:
        for v in adj[u]:
            if v not in d:
                d[v] = d[u] + 1
                queue.append(v)
    return d


def lean_triangles():
    """Read the triangles back from the packed numbers in Data.lean (14 bits per entry)."""
    packed = {}
    with open(os.path.join(ROOT, "TwoGeodesics", "Data.lean")) as f:
        for line in f:
            m = re.match(r"def (d[A-Z]) : Nat := (0x[0-9a-f]+)$", line)
            if m:
                packed[m[1]] = int(m[2], 16)

    def entries(name, count):
        assert packed[name] < 1 << (14 * count)
        return [(packed[name] >> (14 * i)) & 16383 for i in range(count)]

    darts = 8064
    src, tgt, face = (entries(k, darts) for k in ("dS", "dT", "dF"))
    corners = collections.defaultdict(list)
    for s, t, f in zip(src, tgt, face):
        corners[f].append((s, t))
    out = []
    for f in range(len(corners)):
        step = dict(corners[f])
        assert len(step) == 3
        a = min(step)
        out.append((a, step[a], step[step[a]]))
        assert step[out[-1][2]] == a
    return out


def rotated(t):
    k = t.index(min(t))
    return t[k:] + t[:k]


def main():
    n0, old = load("counterexample_450.txt")
    n, faces = load("counterexample_1346.txt")
    adj0, e0 = triangulation(n0, old)
    adj, e = triangulation(n, faces)
    print(f"450-vertex graph:  {n0} vertices, {e0} edges, {len(old)} triangles, sphere: ok")
    print(f"1346-vertex graph: {n} vertices, {e} edges, {len(faces)} triangles, sphere: ok")

    assert n == n0 + len(old)
    expected = set()
    for i, (a, b, c) in enumerate(old):
        z = n0 + i
        expected |= {rotated((a, b, z)), rotated((b, c, z)), rotated((c, a, z))}
    assert expected == {rotated(t) for t in faces}
    print("1346-vertex graph = 450-vertex graph + one vertex inside every triangle: ok")

    diam0 = max(max(distances(adj0, v).values()) for v in range(n0))
    old_in_new = diam = 0
    for v in range(n):
        d = distances(adj, v)
        diam = max(diam, max(d.values()))
        if v < n0:
            old_in_new = max(old_in_new, max(d[u] for u in range(n0)))
    assert diam0 == old_in_new == 14
    print(f"largest distance between two old vertices: {old_in_new}; diameter of the big graph: {diam}")

    lean = lean_triangles()
    assert len(lean) == len(faces) and {rotated(t) for t in lean} == {rotated(t) for t in faces}
    print("TwoGeodesics/Data.lean has exactly the same triangles: ok")


if __name__ == "__main__":
    main()
