#!/usr/bin/env python3
"""Rebuild TwoGeodesics/Data.lean and data/counterexample_1346.txt from data/counterexample_450.txt.

    python3 scripts/make_lean_data.py --check     compare with the files in the repository
    python3 scripts/make_lean_data.py --write     overwrite them

Plain Python 3, no packages. Nothing here has to be trusted: Lean re-checks every property of the numbers it uses.

The numbers are packed 14 bits per entry. A dart is a directed edge; darts are numbered in lexicographic order.
  dS, dT  source and target of a dart          dR  the reversed dart
  dN, dP  next and previous dart round the source vertex (the rotation system)
  dB      first dart of a vertex               dK  position of a dart in its rotation
  dF      face on the left of a dart           dG  first dart of a face     dH  position of a dart in its face
  dW      for a vertex v, the dart leaving v on the triangle that v is assigned to
  dO      number of vertices assigned to a face
  dX      flux of a dart, modulo 1346          dD  number of neighbours of a vertex among the 450 old ones
  dQ, dU  a spanning tree of the dual graph (dart to the parent, depth)
  dY      K(0), ..., K(29): the bound on the flux of short closed walks
"""
import collections
import os
import random
import sys

from check_graph import ROOT, load

SEED = 1  # chooses which triangle each old vertex is assigned to


def left_faces(faces):
    left = {}
    for i, (a, b, c) in enumerate(faces):
        left[a, b] = left[b, c] = left[c, a] = i
    return left


def solve_flux(faces, weight, mod):
    """Antisymmetric numbers on the darts, modulo `mod`, that add up to weight[f] round every face f."""
    left = left_faces(faces)
    adj = collections.defaultdict(list)
    for a, b in left:
        adj[a].append(b)
    seen, queue, tree = {0}, [0], set()
    for x in queue:
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                queue.append(y)
                tree |= {(x, y), (y, x)}
    parent, order = {0: None}, [0]
    for f in order:
        a, b, c = faces[f]
        for u, v in ((a, b), (b, c), (c, a)):
            if (u, v) not in tree and left[v, u] not in parent:
                parent[left[v, u]] = (f, u, v)
                order.append(left[v, u])
    total = weight[:]
    flux = {d: 0 for d in left}
    for f in reversed(order[1:]):
        g, u, v = parent[f]
        total[g] += total[f]
        flux[v, u] = total[f] % mod
        flux[u, v] = -total[f] % mod
    for w, (a, b, c) in zip(weight, faces):
        assert (flux[a, b] + flux[b, c] + flux[c, a] - w) % mod == 0
    return flux, adj


def closed_walk_bounds(n0, faces, assigned, max_len=30):
    """For each length, how far from 0 (modulo n0 + #faces) the flux of a closed walk can get."""
    mod = n0 + len(faces)
    weight = [1] * len(faces)
    for f in assigned:
        weight[f] += 1
    flux, adj = solve_flux(faces, weight, mod)
    # reach[v] has bit (mod * r + x) set when some walk of the current length from r to v has flux x
    rows = sum(1 << (mod * r) for r in range(n0))
    low = {a: rows * ((1 << a) - 1) for a in set(flux.values())}
    reach = [1 << (mod * v) for v in range(n0)]
    out = [0]
    for _ in range(max_len):
        nxt = []
        for v in range(n0):
            x = 0
            for u in adj[v]:
                a, b = flux[u, v], reach[u]
                if a:
                    b = ((b & ~(low[a] << (mod - a))) << a) | ((b >> (mod - a)) & low[a])
                x |= b
            nxt.append(x)
        reach = nxt
        hit = 0
        for v in range(n0):
            hit |= (reach[v] >> (mod * v)) & ((1 << mod) - 1)
        out.append(max([min(x, mod - x) for x in range(mod) if hit >> x & 1] or [0]))
    return out


def build():
    n0, old = load("counterexample_450.txt")
    rnd = random.Random(SEED)
    around = collections.defaultdict(list)
    for i, t in enumerate(old):
        for v in t:
            around[v].append(i)
    assigned0 = [rnd.choice(around[v]) for v in range(n0)]
    bound = closed_walk_bounds(n0, old, assigned0)

    # put a new vertex into every triangle; it is assigned to one of its own three triangles
    n = n0 + len(old)
    faces, assigned = [], [0] * n
    for i, (a, b, c) in enumerate(old):
        z = n0 + i
        faces += [(a, b, z), (b, c, z), (c, a, z)]
        assigned[z] = 3 * i
    for v in range(n0):
        i = assigned0[v]
        assigned[v] = next(3 * i + k for k in range(3) if v in faces[3 * i + k])

    # K(l - 1) bounds the flux of a closed walk of length l; make K superadditive
    K = [bound[l] for l in range(1, 31)]
    for i in range(1, 30):
        K[i] = max([K[i], K[i - 1]] + [K[a] + K[i - a] for a in range(1, i)])
    assert 2 * K[29] + 68 < n

    weight = [0] * len(faces)
    for f in assigned:
        weight[f] += 1
    flux, _ = solve_flux(faces, weight, n)
    third = {}
    for a, b, c in faces:
        third[a, b], third[b, c], third[c, a] = c, a, b
    darts = sorted(third)
    index = {d: i for i, d in enumerate(darts)}
    m = len(darts)
    src = [u for u, _ in darts]
    tgt = [v for _, v in darts]
    rev = [index[v, u] for u, v in darts]
    nxt, prev = [0] * m, [0] * m
    for u, v in darts:
        nxt[index[v, u]] = index[v, third[u, v]]
    for i, j in enumerate(nxt):
        prev[j] = i
    first, full, old_deg = [0] * n, [0] * n, [0] * n
    for i in reversed(range(m)):
        first[src[i]] = i
        full[src[i]] += 1
        if src[i] < n0 and tgt[i] < n0:
            old_deg[src[i]] += 1
    rank = [0] * m
    for v in range(n):
        d, k = nxt[first[v]], 1
        while d != first[v]:
            rank[d] = k
            k += 1
            d = nxt[d]
    phi = [nxt[r] for r in rev]
    face_of = [0] * m
    for i, (a, b, c) in enumerate(faces):
        for e in ((a, b), (b, c), (c, a)):
            face_of[index[e]] = i
    base = [index[a, b] for a, b, _ in faces]
    pos = [0] * m
    for d in base:
        pos[phi[d]] = 1
        pos[phi[phi[d]]] = 2
    out_dart = [next(d for d in range(first[v], first[v] + full[v]) if face_of[d] == assigned[v]) for v in range(n)]
    up, depth = [0] * len(faces), [0] * len(faces)
    seen, queue = {0}, [0]
    for g in queue:
        d = base[g]
        for _ in range(3):
            h = face_of[rev[d]]
            if h not in seen:
                seen.add(h)
                queue.append(h)
                up[h] = rev[d]
                depth[h] = depth[g] + 1
            d = phi[d]
    up[0] = base[0]

    tables = dict(dS=src, dT=tgt, dR=rev, dN=nxt, dP=prev, dB=first, dK=rank, dF=face_of, dG=base, dH=pos,
                  dW=out_dart, dX=[flux[d] for d in darts], dO=weight, dD=old_deg, dQ=up, dU=depth, dY=K)
    lean = "namespace TwoGeodesics\n"
    lean += "/-! Data of the explicit triangulation: darts in lexicographic order, 14 bits per entry.\n"
    lean += "Made by `scripts/make_lean_data.py`, which explains each table. -/\n"
    for name, values in tables.items():
        assert max(values) < 1 << 14
        lean += f"def {name} : Nat := {hex(sum(x << (14 * i) for i, x in enumerate(values)))}\n"
    lean += "end TwoGeodesics\n"
    graph = f"{n}\n" + "".join(f"{a} {b} {c}\n" for a, b, c in faces)
    return {os.path.join("TwoGeodesics", "Data.lean"): lean,
            os.path.join("data", "counterexample_1346.txt"): graph}


def main():
    if sys.argv[1:] not in (["--check"], ["--write"]):
        sys.exit(__doc__)
    same = True
    for name, text in build().items():
        path = os.path.join(ROOT, name)
        if sys.argv[1] == "--write":
            with open(path, "w") as f:
                f.write(text)
            print("wrote", name)
        else:
            with open(path) as f:
                ok = f.read() == text
            same &= ok
            print(name, "is reproduced exactly" if ok else "DIFFERS")
    sys.exit(0 if same else 1)


if __name__ == "__main__":
    main()
