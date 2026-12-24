import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The question

Does every connected planar graph have two shortest paths whose removal leaves only components with at most half of
all vertices? This file contains only definitions; it is all one has to read to see what is claimed.

Mathlib had no planar graphs to build on, so planarity is stated with a rotation system: a permutation `σ` of the
darts (directed edges) that cycles through the darts leaving each vertex. The faces are the cycles of
`d ↦ σ d.symm`, and the embedding is in the sphere when `V + F = E + 2` (the graph is connected).
-/

namespace TwoGeodesics

variable {V : Type} (G : SimpleGraph V)

/-- Reversing darts, as a permutation. -/
def flip : Equiv.Perm G.Dart :=
  ⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm, fun d => d.symm_symm, fun d => d.symm_symm⟩

/-- `σ` is a rotation system: its cycles are exactly the sets of darts leaving a common vertex. -/
def IsRotation (σ : Equiv.Perm G.Dart) : Prop :=
  ∀ d e : G.Dart, σ.SameCycle d e ↔ d.fst = e.fst

/-- The number of faces of a rotation system. -/
noncomputable def faces (σ : Equiv.Perm G.Dart) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (σ * flip G)))

/-- A connected graph with at least one edge that has an embedding in the sphere. -/
def IsConnectedPlanar : Prop :=
  G.Connected ∧ G ≠ ⊥ ∧ ∃ σ : Equiv.Perm G.Dart, IsRotation G σ ∧
    Nat.card V + faces G σ = Nat.card G.edgeSet + 2

/-- After deleting `S`, every component has at most half of all vertices. -/
def IsBalancedSeparator (S : Set V) : Prop :=
  ∀ w : (Sᶜ : Set V), 2 * Nat.card {x : (Sᶜ : Set V) // (G.induce Sᶜ).Reachable w x} ≤ Nat.card V

/-- Two shortest paths of `G` whose union is a balanced separator. -/
def HasTwoGeodesicSeparator : Prop :=
  ∃ (a b c d : V) (p : G.Walk a b) (q : G.Walk c d),
    p.length = G.dist a b ∧ q.length = G.dist c d ∧
      IsBalancedSeparator G {v | v ∈ p.support ∨ v ∈ q.support}

/-- The open question. -/
def Statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsConnectedPlanar G → HasTwoGeodesicSeparator G

end TwoGeodesics
