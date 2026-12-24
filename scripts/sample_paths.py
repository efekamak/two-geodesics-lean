#!/usr/bin/env python3
"""Try random pairs of shortest paths and report the smallest "largest component" seen.

    python3 scripts/sample_paths.py [pairs] [seed]

Plain Python 3, no packages. This is only a sanity test that does not use the proof: a pair of shortest paths
that left no component with more than 673 vertices would contradict the theorem.
"""
import random
import sys

from check_graph import distances, load, triangulation


def random_path(rnd, adj, s, far):
    """A random shortest path from s, to a farthest vertex or to a random one."""
    d = distances(adj, s)
    top = max(d.values())
    t = rnd.choice([v for v in d if d[v] == top]) if far else rnd.randrange(len(adj))
    path = [t]
    while path[-1] != s:
        u = path[-1]
        path.append(rnd.choice([v for v in adj[u] if d[v] == d[u] - 1]))
    return path


def largest_component(adj, removed):
    seen = set(removed)
    best = 0
    for s in range(len(adj)):
        if s in seen:
            continue
        seen.add(s)
        comp = [s]
        for u in comp:
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    comp.append(v)
        best = max(best, len(comp))
    return best


def main():
    pairs = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
    rnd = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
    n, faces = load("counterexample_1346.txt")
    adj, _ = triangulation(n, faces)
    worst = n
    for i in range(pairs):
        far = i % 4 != 0
        p = random_path(rnd, adj, rnd.randrange(n), far)
        # half of the time the second path starts next to an end of the first, to close up a loop
        s = rnd.choice(adj[p[0]]) if i % 2 else rnd.randrange(n)
        q = random_path(rnd, adj, s, far)
        worst = min(worst, largest_component(adj, p + q))
    print(f"{pairs} pairs: the largest component always had at least {worst} vertices (half of {n} is {n // 2})")
    assert 2 * worst > n


if __name__ == "__main__":
    main()
