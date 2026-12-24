import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Support.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Data.Set.Card

/-!
# Counting the edges between classes of faces

The abstract part (`Abstract/`) shows: in a triangulated sphere with a suitable table of closed-walk fluxes, no set of
at most 30 vertices leaves only small components. This file contains Euler's formula for a partition of the triangles
into connected classes whose borders lie inside `S`: the borders have at most `|S| + F - 2` edges, where `F` is the
number of classes (`count`, stated for darts).
-/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Finset Relation

namespace Sep

section rank
variable {α : Type*}
inductive Lv (R : α → Prop) (st : α → α → Prop) : ℕ → α → Prop
  | root {x} : R x → Lv R st 0 x
  | step {n x y} : st x y → Lv R st n y → Lv R st (n + 1) x

theorem exists_rank (R : α → Prop) (st : α → α → Prop)
    (h : ∀ A : α → Prop, (∀ x, R x → A x) → (∀ x y, A y → st x y → A x) → ∀ x, A x) :
    ∃ ρ : α → ℕ, ∀ x, ¬ R x → ∃ y, st x y ∧ ρ y < ρ x := by
  classical
  have ex : ∀ x, ∃ n, Lv R st n x :=
    h _ (fun x hx => ⟨0, .root hx⟩) (fun x y ⟨n, hn⟩ s => ⟨n + 1, .step s hn⟩)
  refine ⟨fun x => Nat.find (ex x), fun x hx => ?_⟩
  have h1 := Nat.find_spec (ex x)
  show ∃ y, st x y ∧ Nat.find (ex y) < Nat.find (ex x)
  generalize Nat.find (ex x) = n at h1
  cases h1 with
  | root h => exact (hx h).elim
  | step s hy => exact ⟨_, s, Nat.lt_succ_of_le (Nat.find_min' _ hy)⟩
end rank

/-- A triangulation of the sphere, given by its darts, its rotation system `nx` and its triangles. `fv` assigns to every
vertex one of the triangles at it. -/
structure PMap (V D Fc : Type) [Fintype V] [Fintype D] [Fintype Fc] where
  src : D → V
  tgt : D → V
  rv : D → D
  nx : Equiv.Perm D
  fc : D → Fc
  fv : V → Fc
  src_rv : ∀ d, src (rv d) = tgt d
  tgt_rv : ∀ d, tgt (rv d) = src d
  rv_rv : ∀ d, rv (rv d) = d
  ne : ∀ d, src d ≠ tgt d
  src_nx : ∀ d, src (nx d) = src d
  fc_ph : ∀ d, fc (nx (rv d)) = fc d
  ph3 : ∀ d, nx (rv (nx (rv (nx (rv d))))) = d
  same : ∀ d e, fc d = fc e → e = d ∨ e = nx (rv d) ∨ e = nx (rv (nx (rv d)))
  fv_ok : ∀ v, ∃ d, src d = v ∧ fc d = fv v
  conn : ∀ A : V → Prop, (∃ v, A v) → (∀ d, A (src d) → A (tgt d)) → ∀ v, A v
  dconn : ∀ A : Fc → Prop, (∃ f, A f) → (∀ d, A (fc d) → A (fc (rv d))) → ∀ f, A f
  euler : 2 * Fintype.card Fc + 2 * Fintype.card V = Fintype.card D + 4

variable {V D Fc : Type} [Fintype V] [Fintype D] [Fintype Fc] [DecidableEq V] [DecidableEq D] [DecidableEq Fc]
variable (m : PMap V D Fc)

theorem PMap.src_ph (d : D) : m.src (m.nx (m.rv d)) = m.tgt d := by rw [m.src_nx, m.src_rv]

/-- `d` crosses the vertex set `A`. -/
def PMap.Cr (A : V → Prop) (d : D) : Prop := ¬ (A (m.src d) ↔ A (m.tgt d))

theorem PMap.cr_rv {A : V → Prop} {d : D} : m.Cr A (m.rv d) ↔ m.Cr A d := by
  unfold PMap.Cr; rw [m.src_rv, m.tgt_rv]; tauto

/-- A triangle crossed by a cut is crossed at least twice. -/
theorem PMap.cr_two {A : V → Prop} {d : D} (h : m.Cr A d) : ∃ e, e ≠ d ∧ m.fc e = m.fc d ∧ m.Cr A e := by
  have h1 := m.src_ph d
  have h2 := m.src_ph (m.nx (m.rv d))
  have h3 := m.src_ph (m.nx (m.rv (m.nx (m.rv d))))
  rw [m.ph3] at h3
  by_cases h4 : m.Cr A (m.nx (m.rv d))
  · refine ⟨_, ?_, m.fc_ph d, h4⟩
    intro h5; rw [h5] at h1; exact m.ne d h1
  · refine ⟨m.nx (m.rv (m.nx (m.rv d))), ?_, by rw [m.fc_ph, m.fc_ph], ?_⟩
    · intro h5; rw [h5] at h3; exact m.ne d h3
    · unfold PMap.Cr at *; rw [h1] at h4; rw [h2, ← h3]; tauto

/-- Removing (the duals of) a forest of faces keeps the vertices connected. -/
theorem PMap.forest (NR : Fc → Prop) (ρ : Fc → ℕ) (p : Fc → D)
    (hp : ∀ f, NR f → m.fc (p f) = f ∧ ρ (m.fc (m.rv (p f))) < ρ f)
    (A : V → Prop) (h1 : ∃ v, A v) (h2 : ∃ v, ¬ A v) :
    ∃ d, ¬ A (m.src d) ∧ A (m.tgt d) ∧ ∀ f, NR f → d ≠ p f ∧ d ≠ m.rv (p f) := by
  classical
  by_contra hcon
  push Not at hcon
  have key : ∀ d, m.Cr A d → ∃ f, NR f ∧ (d = p f ∨ d = m.rv (p f)) := by
    have aux : ∀ d, ¬ A (m.src d) → A (m.tgt d) → ∃ f, NR f ∧ (d = p f ∨ d = m.rv (p f)) := by
      intro d a b; obtain ⟨f, hf, h⟩ := hcon d a b
      exact ⟨f, hf, or_iff_not_imp_left.2 h⟩
    intro d hd
    by_cases ha : A (m.src d)
    · obtain ⟨f, hf, h⟩ := aux (m.rv d) (by rw [m.src_rv]; unfold PMap.Cr at hd; tauto) (by rwa [m.tgt_rv])
      refine ⟨f, hf, ?_⟩
      rcases h with h | h
      · right; rw [← h, m.rv_rv]
      · left; rw [← m.rv_rv d, h, m.rv_rv]
    · exact aux d ha (by unfold PMap.Cr at hd; tauto)
  have ex : ∃ d, m.Cr A d := by
    by_contra hn; push Not at hn
    obtain ⟨v, hv⟩ := h2
    exact hv (m.conn A h1 (fun d hd => by have := hn d; unfold PMap.Cr at this; tauto) v)
  let Q : Finset Fc := univ.filter (fun f => NR f ∧ m.Cr A (p f))
  have hQ : Q.Nonempty := by
    obtain ⟨d, hd⟩ := ex
    obtain ⟨f, hf, h | h⟩ := key d hd
    · exact ⟨f, by simp [Q, hf, ← h, hd]⟩
    · exact ⟨f, by simp only [Q, mem_filter, mem_univ, true_and]; exact ⟨hf, m.cr_rv.1 (h ▸ hd)⟩⟩
  obtain ⟨f, hf, hmax⟩ := Q.exists_max_image ρ hQ
  simp only [Q, mem_filter, mem_univ, true_and] at hf hmax
  obtain ⟨e, he1, he2, he3⟩ := m.cr_two hf.2
  rw [(hp f hf.1).1] at he2
  obtain ⟨g, hg, h | h⟩ := key e he3
  · have : g = f := by rw [← (hp g hg).1, ← h, he2]
    subst this; exact he1 h
  · have h3 := (hp g hg).2
    rw [← h, he2] at h3
    exact absurd (hmax g ⟨hg, m.cr_rv.1 (h ▸ he3)⟩) (by omega)

/-- Partition of the faces with connected classes and borders inside `S`. -/
structure Good (S : Finset V) (κ : Fc → Fc) : Prop where
  con : ∀ f g, κ f = κ g → ReflTransGen (fun f g => ∃ d, m.fc d = f ∧ m.fc (m.rv d) = g ∧ κ f = κ g) f g
  bd : ∀ d, κ (m.fc d) ≠ κ (m.fc (m.rv d)) → m.src d ∈ S ∧ m.tgt d ∈ S
  wt : ∀ i, 2 * (univ.filter (fun v => v ∉ S ∧ κ (m.fv v) = i)).card ≤ Fintype.card V + 8

/-- The darts on borders between classes. -/
def Y (κ : Fc → Fc) : Finset D := univ.filter (fun d => κ (m.fc d) ≠ κ (m.fc (m.rv d)))
/-- The classes. -/
def lab (κ : Fc → Fc) : Finset Fc := univ.image κ

theorem count {S : Finset V} {κ : Fc → Fc} (h : Good m S κ) (hS : S.Nonempty) :
    (Y m κ).card + 4 ≤ 2 * S.card + 2 * (lab κ).card := by
  classical
  have hrep : ∀ i ∈ lab κ, ∃ f, κ f = i := by intro i hi; simpa [lab] using hi
  choose! rep hrep using hrep
  have hr : ∀ f, κ (rep (κ f)) = κ f := fun f => hrep _ (by simp [lab])
  obtain ⟨ρ, hρ⟩ := exists_rank (fun f => f = rep (κ f))
    (fun f g => ∃ d, m.fc d = f ∧ m.fc (m.rv d) = g ∧ κ f = κ g) (by
      intro A h1 h2 f
      have h3 := h.con f (rep (κ f)) (hr f).symm
      have h4 : A (rep (κ f)) := h1 _ (by rw [hr])
      generalize rep (κ f) = g at h3 h4
      induction h3 using ReflTransGen.head_induction_on with
      | refl => exact h4
      | head s _ ih => exact h2 _ _ ih s)
  have hp : ∀ f, ¬ f = rep (κ f) → ∃ d, m.fc d = f ∧ κ f = κ (m.fc (m.rv d)) ∧ ρ (m.fc (m.rv d)) < ρ f := by
    intro f hf; obtain ⟨g, ⟨d, h1, h2, h3⟩, h4⟩ := hρ f hf
    exact ⟨d, h1, by rw [h2]; exact h3, by rw [h2]; exact h4⟩
  haveI : Nonempty D := ⟨(m.fv_ok hS.choose).choose⟩
  choose! p hp1 hp2 hp3 using hp
  obtain ⟨σ, hσ⟩ := exists_rank (fun v => v ∈ S)
    (fun v w => ∃ d, m.src d = v ∧ m.tgt d = w ∧ ∀ f, ¬ f = rep (κ f) → d ≠ p f ∧ d ≠ m.rv (p f)) (by
      intro A h1 h2 v
      by_contra hv
      obtain ⟨d, a, b, c⟩ := m.forest (fun f => ¬ f = rep (κ f)) ρ p (fun f hf => ⟨hp1 f hf, hp3 f hf⟩) A
        ⟨_, h1 _ hS.choose_spec⟩ ⟨v, hv⟩
      exact a (h2 _ _ b ⟨d, rfl, rfl, c⟩))
  have hq : ∀ v, v ∉ S → ∃ d, m.src d = v ∧ σ (m.tgt d) < σ v ∧ ∀ f, ¬ f = rep (κ f) → d ≠ p f ∧ d ≠ m.rv (p f) := by
    intro v hv; obtain ⟨w, ⟨d, h1, h2, h3⟩, h4⟩ := hσ v hv
    exact ⟨d, h1, by rw [h2]; exact h4, h3⟩
  choose! q hq1 hq2 hq3 using hq
  let NR : Finset Fc := univ.filter (fun f => ¬ f = rep (κ f))
  let P1 := NR.image p
  let P2 := NR.image (fun f => m.rv (p f))
  let Q1 := Sᶜ.image q
  let Q2 := Sᶜ.image (fun v => m.rv (q v))
  have rinj : Function.Injective m.rv := fun a b hab => by rw [← m.rv_rv a, hab, m.rv_rv]
  have mNR : ∀ f, f ∈ NR ↔ ¬ f = rep (κ f) := by simp [NR]
  have pinj : Set.InjOn p NR := by
    intro a ha b hb hab
    rw [← hp1 a ((mNR a).1 ha), hab, hp1 b ((mNR b).1 hb)]
  have qinj : Set.InjOn q (Sᶜ : Finset V) := by
    intro a ha b hb hab
    rw [← hq1 a (by simpa using ha), hab, hq1 b (by simpa using hb)]
  have c1 : P1.card = NR.card := card_image_of_injOn pinj
  have c2 : P2.card = NR.card := card_image_of_injOn (fun a ha b hb hab => pinj ha hb (rinj hab))
  have c3 : Q1.card = Sᶜ.card := card_image_of_injOn qinj
  have c4 : Q2.card = Sᶜ.card := card_image_of_injOn (fun a ha b hb hab => qinj ha hb (rinj hab))
  have cNR : NR.card + (lab κ).card = Fintype.card Fc := by
    have h1 : (univ.filter (fun f => f = rep (κ f))).card = (lab κ).card := by
      apply card_bij (fun f _ => κ f)
      · intro f _; simp [lab]
      · intro a ha b hb hab
        rw [(mem_filter.1 ha).2, (mem_filter.1 hb).2, hab]
      · intro i hi; exact ⟨rep i, by simp [hrep i hi], hrep i hi⟩
    rw [← h1, add_comm]
    exact card_filter_add_card_filter_not (s := univ) (fun f => f = rep (κ f))
  have mY : ∀ d, d ∈ Y m κ ↔ κ (m.fc d) ≠ κ (m.fc (m.rv d)) := by simp [Y]
  have d1 : Disjoint (Y m κ) P1 := by
    rw [disjoint_right]; intro d hd hy
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hd
    have := (mNR f).1 hf
    exact (mY _).1 hy (by rw [hp1 f this]; exact hp2 f this)
  have d2 : Disjoint (Y m κ ∪ P1) P2 := by
    rw [disjoint_right]; intro d hd hy
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hd
    have hf' := (mNR f).1 hf
    rcases mem_union.1 hy with hy | hy
    · exact (mY _).1 hy (by rw [m.rv_rv, hp1 f hf']; exact (hp2 f hf').symm)
    · obtain ⟨g, hg, e⟩ := mem_image.1 hy
      have hg' := (mNR g).1 hg
      have e1 : m.fc (m.rv (p f)) = g := by rw [← e, hp1 g hg']
      have e2 : m.fc (m.rv (p g)) = f := by rw [e, m.rv_rv, hp1 f hf']
      have h1 := hp3 f hf'; have h2 := hp3 g hg'
      rw [e1] at h1; rw [e2] at h2; omega
  have d3 : Disjoint (Y m κ ∪ P1 ∪ P2) Q1 := by
    rw [disjoint_right]; intro d hd hy
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hd
    have hv' : v ∉ S := by simpa using hv
    rcases mem_union.1 hy with hy | hy
    · rcases mem_union.1 hy with hy | hy
      · have := (h.bd _ ((mY _).1 hy)).1; rw [hq1 v hv'] at this; exact hv' this
      · obtain ⟨g, hg, e⟩ := mem_image.1 hy; exact (hq3 v hv' g ((mNR g).1 hg)).1 e.symm
    · obtain ⟨g, hg, e⟩ := mem_image.1 hy; exact (hq3 v hv' g ((mNR g).1 hg)).2 e.symm
  have d4 : Disjoint (Y m κ ∪ P1 ∪ P2 ∪ Q1) Q2 := by
    rw [disjoint_right]; intro d hd hy
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hd
    have hv' : v ∉ S := by simpa using hv
    rcases mem_union.1 hy with hy | hy
    · rcases mem_union.1 hy with hy | hy
      · rcases mem_union.1 hy with hy | hy
        · have := (h.bd _ ((mY _).1 hy)).2; rw [m.tgt_rv, hq1 v hv'] at this; exact hv' this
        · obtain ⟨g, hg, e⟩ := mem_image.1 hy
          exact (hq3 v hv' g ((mNR g).1 hg)).2 (by rw [e, m.rv_rv])
      · obtain ⟨g, hg, e⟩ := mem_image.1 hy
        exact (hq3 v hv' g ((mNR g).1 hg)).1 (rinj e).symm
    · obtain ⟨w, hw, e⟩ := mem_image.1 hy
      have hw' : w ∉ S := by simpa using hw
      have e1 : m.tgt (q v) = w := by rw [← m.src_rv, ← e, hq1 w hw']
      have e2 : m.tgt (q w) = v := by rw [e, m.tgt_rv, hq1 v hv']
      have h1 := hq2 v hv'; have h2 := hq2 w hw'
      rw [e1] at h1; rw [e2] at h2; omega
  have tot := card_le_univ (Y m κ ∪ P1 ∪ P2 ∪ Q1 ∪ Q2)
  rw [card_union_of_disjoint d4, card_union_of_disjoint d3, card_union_of_disjoint d2,
    card_union_of_disjoint d1, c1, c2, c3, c4] at tot
  have cS := card_compl_add_card S
  have := m.euler
  omega

end Sep
