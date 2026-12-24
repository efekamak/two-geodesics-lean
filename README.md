# two-geodesics-lean

[![Lean build](https://github.com/efekamak/two-geodesics-lean/actions/workflows/build.yml/badge.svg)](https://github.com/efekamak/two-geodesics-lean/actions/workflows/build.yml)

An explicit planar graph in which no two shortest paths form a balanced separator, with a Lean 4 + Mathlib proof.

**By efekamak, 24 December 2026.**

> **Theorem.** There is a connected planar graph with 1346 vertices such that, whichever two shortest paths are
> deleted, some component keeps more than half of the 1346 vertices.

"Half" means half of all vertices of the graph. The two paths may cross, coincide, or be single vertices. Both are
shortest paths in the whole graph.

This answers, with **no**, Problem 31 (contributed by Julien Codsi) of the
[open problems for the 2026 Barbados Graph Theory Workshop](https://web.math.princeton.edu/~pds/barbados26/problems.pdf):
does every planar graph have a balanced separator that is the union of two shortest paths?

**Status.** Lean's kernel checks the whole proof, with no `sorry`, `axiom` or `native_decide`. The graph and the proof
were made with AI assistance, and no mathematician has reviewed them yet. We found no earlier answer as of
24 December 2026, but the search had gaps, listed under [Earlier work](#earlier-work).

## The graph

`data/counterexample_1346.txt` holds the graph: first the number of vertices, then one triangle (three vertices) per
line. It is a triangulation of the sphere with 1346 vertices, 4032 edges and 2688 triangles.

It is built in two steps. `data/counterexample_450.txt` is a triangulation with 450 vertices and diameter 14, found by a
computer search that flips edges. Then one new vertex is put inside each of its 896 triangles and joined to the three
corners. Below, *old* means one of the first 450 vertices (0 to 449) and *new* means one of the other 896.

## What the result says, and what it does not

- **Known before:** three shortest paths always suffice for one half (Thorup), and two always suffice if components
  may keep two thirds of the vertices. The Barbados list explains both. So for one half, three is the right number for
  planar graphs in general.
- **In the terms of Diot and Gavoille:** planar graphs are not *strongly* 2-path separable, already when all vertices
  and edges have the same weight. "Strongly" means that both paths are shortest in the whole graph.
- **Still open here:** their wider question, whether planar graphs are 2-path separable. There the second path only has to
  be shortest after the first one is deleted. This repository does **not** settle that.
- The graph is not claimed to be the smallest one. See [A smaller graph](#a-smaller-graph).

## Why it works

**The idea.** Two shortest paths have few vertices together, about twice the diameter. To cut a sphere in half one
needs a closed curve, and in this graph every closed curve that comes close to halving it is longer than that. On a round
sphere the two lengths are equal: a great circle is exactly twice as long as the largest distance. The search looked for
a graph on the right side of that borderline.

**The proof.** Let N = 1346 and let P and Q be two shortest paths. Suppose every component left by P ∪ Q has at most N/2
vertices.

1. **Few vertices.** The three neighbours of a new vertex are adjacent to each other, so a new vertex on a
   shortest path is always one of its two ends. Two old vertices are at distance at most 14. So each path has at most 15 old and at
   most 2 new vertices. Let S be the set of old vertices on P ∪ Q; it has at most 30 vertices. Putting the at most 4 new
   vertices back never joins two components, so every component of the graph minus S has at most N/2 + 4 vertices.

2. **Counting with fluxes.** Assign every vertex to one triangle that contains it. Give every directed edge a number
   modulo N, its *flux*, so that reversing an edge changes the sign and the three fluxes anticlockwise round a triangle add up to the number
   of vertices assigned to it. Then the flux along the border of any region is the number of vertices assigned to
   that region, modulo N.

3. **The table (the computer part).** For all closed walks of length at most 30 through old vertices, compute which
   fluxes occur. The flux of a closed walk of length l always lies between −K(l−1) and K(l−1) modulo N, for a list of
   numbers K(0) ≤ … ≤ K(29) = 627 with K(a) + K(b) ≤ K(a+b). Half of N is 673, so a short closed walk never comes near
   halving the graph. Precisely, the proof uses that 2·K(29) + 68 < N.

4. **Few classes of triangles.** Join two neighbouring triangles whenever their common edge does not have both ends in S.
   This splits the triangles into connected classes whose borders run inside S, and each class has at most N/2 + 4
   assigned vertices outside S. Merge neighbouring classes as long as this bound stays true. At the end there are F ≥ 2
   classes, and any two neighbouring classes have more than N/2 + 4 assigned vertices outside S together. Four different classes
   cannot form two such pairs, because that would be more than N vertices. So the classes form a star (one class meets
   all others) or a triangle (three classes that all meet each other).

5. **Short borders.** By Euler's formula the borders have at most |S| + F − 2 edges altogether.
   The border of a class splits into closed walks. So if it has l ≤ 30 edges, step 3 says that the class holds at most
   K(l − 1) vertices. (Modulo N the number could also be close to N, but a class holds at most N/2 + 4 vertices outside S
   and 30 inside.)
   - *Star.* The F − 1 outer classes have borders of lengths l₁, l₂, … with Σ(lᵢ − 1) ≤ |S| − 1 ≤ 29. By step 3 they hold at
     most Σ K(lᵢ − 1) ≤ K(29) vertices together. The centre holds at most N/2 + 34. The sum is less than N, a contradiction.
   - *Triangle.* The three border lengths add up to at most 62. If all are at most 30, the three classes hold at most
     K(a) + K(b) + K(c) vertices with a + b + c ≤ 59, and the table shows this is less than N. If one is longer, the other two
     hold at most K(29) vertices together, and the third at most N/2 + 34. Again the sum is less than N, a contradiction.

The new vertices are only there to make room for the 68 in step 3. They raise N, while the distances between old
vertices and the closed walks through old vertices stay the same.

## Checking it

With [elan](https://github.com/leanprover/elan) installed:

```
lake exe cache get
lake build
lake env lean TwoGeodesics/Axioms.lean
```

`lake build` must finish with no errors. `Axioms.lean` prints the axioms behind the theorem; they should be only
`propext`, `Classical.choice` and `Quot.sound`. Building this repository's own files takes a few minutes after Mathlib is
in place.

We also exported the theorem with `lake env leanexport TwoGeodesics.Counterexample -- two_geodesics_do_not_suffice` and
gave it to [nanoda](https://github.com/ammkrn/nanoda_lib), a separate checker written in Rust. It accepted all 11280
declarations with only the same three axioms.

To see *what* is proved, it is enough to read `TwoGeodesics/Statement.lean`. It contains only definitions: planarity
(by a rotation system and Euler's formula, because Mathlib v4.37.0 has no planar graphs), balanced separators, and the
question itself. The final theorem is `two_geodesics_do_not_suffice : ¬ TwoGeodesics.Statement`.

The graph files can be checked without Lean. These scripts need only Python 3 and run in seconds:

```
python3 scripts/check_graph.py              # both files are sphere triangulations; Data.lean encodes the same graph
python3 scripts/make_lean_data.py --check   # Data.lean and the big graph are reproduced from the 450-vertex graph
python3 scripts/sample_paths.py             # tries 5000 random pairs of shortest paths
```

The last one is only a sanity test and does not use the proof. In 5000 pairs the largest component never had fewer than
731 vertices.

## Files

| File | Content |
|---|---|
| `TwoGeodesics/Statement.lean` | the definitions and the question |
| `TwoGeodesics/Data.lean` | the graph, the fluxes and the bounds K, packed into large numbers |
| `TwoGeodesics/Graph.lean` | the graph is connected and planar; distances between old vertices (step 1) |
| `TwoGeodesics/WalkTable.lean`, `TwoGeodesics/Table/` | the table of closed walks (step 3), in 30 blocks |
| `TwoGeodesics/Abstract/` | steps 2, 4 and 5 for any triangulation with a suitable table |
| `TwoGeodesics/Instance.lean` | the graph satisfies the assumptions of the abstract part |
| `TwoGeodesics/Counterexample.lean` | the rest of step 1 and the final theorem |
| `TwoGeodesics/Axioms.lean` | prints the axioms used |
| `data/` | the two graphs as lists of triangles |
| `scripts/` | the Python checks |

## A smaller graph

The 450-vertex graph seems to be a counterexample already. `scripts/certify_450.py` checks this with a separate exact
computation that takes a few seconds: every set of at most 30 vertices leaves a component with more than 225. The
argument is explained at the top of the script. Unlike the theorem above, this has **not** been checked in Lean.

## Earlier work

- The question goes back to Diot and Gavoille (2009), for graphs with weights and in the wider form described above. Their
  2010 paper lists "Prove or disprove that planar graphs are 2-path separable" as open.
- Problem 31 of the 2026 Barbados list asks the form answered here. The copy we read carries no note of a solution.
- We could not read the long version of the 2010 paper (hal-00507833v3) or a 2011 paper in French by the same group, and
  we could not find Emilie Diot's thesis. If the question was already answered there or elsewhere, please open an issue.

## How this was made

The graph, the proof and the Lean code were produced with AI assistance (Claude) and checked by Lean. No mathematician has
reviewed them. The Lean theorem rests only on Lean's kernel and on the definitions in `Statement.lean`, not on how the
proof was found. The explanation above and the 450-vertex computation have no such guarantee.

## References

- J. Codsi (ed.), *Open Problems for the 2026 Barbados Graph Theory Workshop*, Problem 31.
- E. Diot, C. Gavoille, *On the path separability of planar graphs*, Electronic Notes in Discrete Mathematics, 2009.
- E. Diot, C. Gavoille, *Path separability of graphs*, FAW 2010, LNCS 6213, pp. 262–273.
- M. Thorup, *Compact oracles for reachability and approximate distances in planar digraphs*, Journal of the ACM, 2004.
- I. Abraham, C. Gavoille, *Object location using path separators*, PODC 2006.

## Citing

See `CITATION.cff`, or GitHub's "Cite this repository" button.

## License

Apache License 2.0, see `LICENSE`.
