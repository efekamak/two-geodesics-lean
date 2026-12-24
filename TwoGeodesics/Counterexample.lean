import TwoGeodesics.Instance
import TwoGeodesics.Table.Block00
import TwoGeodesics.Table.Block01
import TwoGeodesics.Table.Block02
import TwoGeodesics.Table.Block03
import TwoGeodesics.Table.Block04
import TwoGeodesics.Table.Block05
import TwoGeodesics.Table.Block06
import TwoGeodesics.Table.Block07
import TwoGeodesics.Table.Block08
import TwoGeodesics.Table.Block09
import TwoGeodesics.Table.Block10
import TwoGeodesics.Table.Block11
import TwoGeodesics.Table.Block12
import TwoGeodesics.Table.Block13
import TwoGeodesics.Table.Block14
import TwoGeodesics.Table.Block15
import TwoGeodesics.Table.Block16
import TwoGeodesics.Table.Block17
import TwoGeodesics.Table.Block18
import TwoGeodesics.Table.Block19
import TwoGeodesics.Table.Block20
import TwoGeodesics.Table.Block21
import TwoGeodesics.Table.Block22
import TwoGeodesics.Table.Block23
import TwoGeodesics.Table.Block24
import TwoGeodesics.Table.Block25
import TwoGeodesics.Table.Block26
import TwoGeodesics.Table.Block27
import TwoGeodesics.Table.Block28
import TwoGeodesics.Table.Block29
/-!
# The counterexample

A shortest path meets at most 15 of the 450 old vertices and at most two added ones (`cnt`), so the abstract theorem
applies to two shortest paths.
-/
namespace TwoGeodesics
open Finset Relation

theorem allchk : ∀ i, i < 30 → chk (i * 15) = true := by
  intro i hi
  match i, hi with
  | 0, _ => exact chk0
  | 1, _ => exact chk1
  | 2, _ => exact chk2
  | 3, _ => exact chk3
  | 4, _ => exact chk4
  | 5, _ => exact chk5
  | 6, _ => exact chk6
  | 7, _ => exact chk7
  | 8, _ => exact chk8
  | 9, _ => exact chk9
  | 10, _ => exact chk10
  | 11, _ => exact chk11
  | 12, _ => exact chk12
  | 13, _ => exact chk13
  | 14, _ => exact chk14
  | 15, _ => exact chk15
  | 16, _ => exact chk16
  | 17, _ => exact chk17
  | 18, _ => exact chk18
  | 19, _ => exact chk19
  | 20, _ => exact chk20
  | 21, _ => exact chk21
  | 22, _ => exact chk22
  | 23, _ => exact chk23
  | 24, _ => exact chk24
  | 25, _ => exact chk25
  | 26, _ => exact chk26
  | 27, _ => exact chk27
  | 28, _ => exact chk28
  | 29, _ => exact chk29
  | n + 30, h => exact absurd h (by omega)

theorem K_sup : ∀ a b : Fin 30, a.val + b.val ≤ 29 → get dY a + get dY b ≤ get dY (a.val + b.val) := by decide +kernel
theorem K_3 : ∀ a b c : Fin 30, a.val + b.val + c.val ≤ 59 → get dY a + get dY b + get dY c < 1346 := by decide +kernel

noncomputable def tb : Sep.Tab mp 1346 (fun m => get dY m) (fun v => v.val < 450) where
  b := fun d => ((Xv d : ℕ) : ZMod 1346)
  b_rv := by
    intro d
    apply eq_neg_of_add_eq_zero_right
    show ((Xv d : ℕ) : ZMod 1346) + ((Xv (rv d) : ℕ) : ZMod 1346) = 0
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero (X_rv d)
  b_face := by
    intro f
    show ∑ d ∈ univ.filter (fun d => fc d = f), ((Xv d : ℕ) : ZMod 1346) = ((univ.filter (fun v => fc (dw v) = f)).card : ZMod 1346)
    rw [cardf, ← Nat.cast_sum, sum3, sum3, ZMod.natCast_eq_natCast_iff']
    exact (X_face f).2.2.2
  hN := by simp
  sup := by intro a b h; exact K_sup ⟨a, by omega⟩ ⟨b, by omega⟩ h
  K29 := by decide +kernel
  K3 := by intro a b c h1 h2 h3 h; exact K_3 ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ h
  tab := by
    intro l g h1 h2 h0 h3 h4
    have w := walkW l g h0 h3
    have h5 : src (g l) = src (g 0) := h4
    rw [h5] at w
    have hr : (src (g 0)).val < 450 := h0 0
    generalize (src (g 0)).val = r at w hr
    have hd := Nat.div_add_mod r 15
    have hm := Nat.mod_lt r (show 0 < 15 by norm_num)
    have t := table (r / 15 * 15) (allchk _ (by omega)) X_all h1 h2 w (by omega) (by omega)
    have hz : (((∑ i ∈ range l, Xv (g i)) % 1346 : ℕ) : ZMod 1346) = ∑ i ∈ range l, ((Xv (g i) : ℕ) : ZMod 1346) := by
      rw [ZMod.natCast_mod, Nat.cast_sum]
    have hlt : (∑ i ∈ range l, Xv (g i)) % 1346 < 1346 := Nat.mod_lt _ (by norm_num)
    rw [← hz]
    generalize (∑ i ∈ range l, Xv (g i)) % 1346 = y at t hlt
    rcases t with t | t
    · refine ⟨(y : ℤ), ?_, by push_cast; rfl⟩
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast t
    · refine ⟨(y : ℤ) - 1346, ?_, ?_⟩
      · have t' : 1346 ≤ y + get dY (l - 1) := t
        rw [abs_of_nonpos (by omega)]; push_cast; omega
      · have : ((1346 : ℕ) : ZMod 1346) = 0 := ZMod.natCast_self 1346
        push_cast at this ⊢; rw [this, sub_zero]

theorem ph_nx : ∀ e : Dt, tgt (ph (nx e)) = tgt e ∧ src (ph (nx e)) = tgt (nx e) := finAll _ 13 (by norm_num) (by decide +kernel)
theorem z3 : ∀ d : Dt, (src d).val < 450 ∨ d = bs (src d) ∨ d = nx (bs (src d)) ∨ d = nx (nx (bs (src d))) :=
  finAll _ 13 (by norm_num) (by decide +kernel)
theorem z5 : ∀ v : Vx, v.val < 450 ∨ nx (nx (nx (bs v))) = bs v := finAll _ 13 (by norm_num) (by decide +kernel)

theorem adj_nx (e : Dt) : T.Adj (tgt (nx e)) (tgt e) := ⟨ph (nx e), (ph_nx e).2, (ph_nx e).1⟩

/-- The neighbours of an added vertex are pairwise adjacent. -/
theorem nbz {z x y : Vx} (hz : ¬ z.val < 450) (h1 : T.Adj z x) (h2 : T.Adj z y) : x = y ∨ T.Adj x y := by
  obtain ⟨d, rfl, rfl⟩ := h1
  obtain ⟨e, he, rfl⟩ := h2
  have a := (z3 d).resolve_left hz
  have b := (z3 e).resolve_left (by rw [he]; exact hz)
  have c := (z5 (src d)).resolve_left hz
  rw [he] at b
  generalize bs (src d) = f at a b c
  have e0 := adj_nx f
  have e1 := adj_nx (nx f)
  have e2 := adj_nx (nx (nx f))
  rw [c] at e2
  rcases a with a | a | a <;> rcases b with b | b | b <;> rw [a, b]
  · exact Or.inl rfl
  · exact Or.inr e0.symm
  · exact Or.inr e2
  · exact Or.inr e0
  · exact Or.inl rfl
  · exact Or.inr e1.symm
  · exact Or.inr e2.symm
  · exact Or.inr e1
  · exact Or.inl rfl

theorem nb_lt {z x : Vx} (hz : ¬ z.val < 450) (h : T.Adj z x) : x.val < 450 := by
  obtain ⟨d, rfl, rfl⟩ := h; exact (nb_old d).resolve_left hz

/-- An added vertex on a shortest path is one of its ends. -/
theorem ends {a b z : Vx} (p : T.Walk a b) (hp : p.length = T.dist a b) (hz : ¬ z.val < 450) (hm : z ∈ p.support) :
    z = a ∨ z = b := by
  by_contra hn; push Not at hn
  obtain ⟨q, r, rfl⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.1 hm
  rw [SimpleGraph.Walk.length_append] at hp
  have hq : ∃ x, T.Adj z x ∧ ∃ s : T.Walk a x, s.length + 1 = q.length := by
    have : q.length = q.reverse.length := by simp
    rw [this]
    cases q.reverse with
    | nil => exact absurd rfl hn.1
    | cons h s => exact ⟨_, h, s.reverse, by simp⟩
  have hr : ∃ y, T.Adj z y ∧ ∃ s : T.Walk y b, s.length + 1 = r.length := by
    cases r with
    | nil => exact absurd rfl hn.2
    | cons h s => exact ⟨_, h, s, by simp⟩
  obtain ⟨x, hx, s, hs⟩ := hq
  obtain ⟨y, hy, t, ht⟩ := hr
  rcases nbz hz hx hy with h | h
  · subst h
    have := SimpleGraph.dist_le (s.append t); rw [SimpleGraph.Walk.length_append] at this; omega
  · have := SimpleGraph.dist_le (s.append (SimpleGraph.Walk.cons h t))
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons] at this; omega

theorem cnt {a b : Vx} (p : T.Walk a b) (hp : p.length = T.dist a b) :
    (p.support.toFinset.filter (fun v => v.val < 450)).card ≤ 15 ∧ (p.support.toFinset.filter (fun v => ¬ v.val < 450)).card ≤ 2 := by
  have h1 : p.support.toFinset.filter (fun v => ¬ v.val < 450) ⊆ {a, b} := by
    intro z hz; simp only [mem_filter, List.mem_toFinset] at hz
    simpa using ends p hp hz.2 hz.1
  refine ⟨?_, (card_le_card h1).trans card_le_two⟩
  have h2 := card_filter_add_card_filter_not (s := p.support.toFinset) (fun v => v.val < 450)
  have h3 := List.toFinset_card_le p.support
  rw [SimpleGraph.Walk.length_support] at h3
  have h4 := dist_le a b
  by_cases hab : a = b
  · subst hab; rw [SimpleGraph.dist_self] at hp; omega
  · have h5 : ex a + ex b ≤ (p.support.toFinset.filter (fun v => ¬ v.val < 450)).card := by
      by_cases ha : a.val < 450 <;> by_cases hb : b.val < 450
      · simp [ex, ha, hb]
      · have : ({b} : Finset Vx) ⊆ p.support.toFinset.filter (fun v => ¬ v.val < 450) := by
          intro z hz; rw [mem_singleton] at hz; subst hz; simpa using hb
        have := card_le_card this; simpa [ex, ha, hb] using this
      · have : ({a} : Finset Vx) ⊆ p.support.toFinset.filter (fun v => ¬ v.val < 450) := by
          intro z hz; rw [mem_singleton] at hz; subst hz; simpa using ha
        have := card_le_card this; simpa [ex, ha, hb] using this
      · have : ({a, b} : Finset Vx) ⊆ p.support.toFinset.filter (fun v => ¬ v.val < 450) := by
          intro z hz; rw [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · simpa using ha
          · simpa using hb
        have := card_le_card this; rw [card_pair hab] at this; simpa [ex, ha, hb] using this
    omega

/-- However two shortest paths of `T` are chosen, deleting them leaves a component with more than half of all vertices. -/
theorem no_separator : ¬ HasTwoGeodesicSeparator T := by
  rintro ⟨a, b, c, d, p, q, hp, hq, hb⟩
  obtain ⟨U, hU⟩ : ∃ U : Finset Vx, U = p.support.toFinset ∪ q.support.toFinset := ⟨_, rfl⟩
  have hS : ({v | v ∈ p.support ∨ v ∈ q.support} : Set Vx) = (U : Set Vx) := by rw [hU]; ext v; simp
  rw [hS] at hb
  have c1 : (U.filter (fun v => v.val < 450)).card ≤ 30 := by
    rw [hU, filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add (cnt p hp).1 (cnt q hq).1)
  have c2 : (U.filter (fun v => ¬ v.val < 450)).card ≤ 4 := by
    rw [hU, filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add (cnt p hp).2 (cnt q hq).2)
  obtain ⟨S, s1, s2, s3, s4⟩ : ∃ S : Finset Vx, (∀ v ∈ U, v.val < 450 → v ∈ S) ∧ (∀ v ∈ S, v.val < 450) ∧ S.card ≤ 30 ∧ S.Nonempty := by
    by_cases h : (U.filter (fun v => v.val < 450)).Nonempty
    · exact ⟨_, fun v h1 h2 => mem_filter.2 ⟨h1, h2⟩, fun v hv => (mem_filter.1 hv).2, c1, h⟩
    · refine ⟨{0}, fun v h1 h2 => absurd ⟨v, mem_filter.2 ⟨h1, h2⟩⟩ h, ?_, by simp, by simp⟩
      intro v hv; rw [mem_singleton] at hv; subst hv; decide
  refine Sep.main tb S s3 s4 s2 ?_
  intro v hv C hC
  have nS : ∀ x y, x ∉ S → ReflTransGen (Sep.aS mp S) x y → y ∉ S := by
    intro x y hx h; induction h with
    | refl => exact hx
    | tail _ h _ => exact h.2.1
  have sym : ∀ x y, ReflTransGen (Sep.aS mp S) x y → ReflTransGen (Sep.aS mp S) y x := by
    intro x y h; induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨h1, h2, d, h3, h4⟩ := h
      exact ReflTransGen.head ⟨h2, h1, rv d, (src_rv d).trans h4, (tgt_rv d).trans h3⟩ ih
  have cs : ∀ x, x ∈ ((U : Set Vx)ᶜ : Set Vx) ↔ x ∉ U := by intro x; simp
  have key : ∀ u (hu : u ∈ ((U : Set Vx)ᶜ : Set Vx)) w, ReflTransGen (Sep.aS mp S) u w →
      (∀ h : w ∈ ((U : Set Vx)ᶜ : Set Vx), (T.induce (U : Set Vx)ᶜ).Reachable ⟨u, hu⟩ ⟨w, h⟩) ∧
      (w ∈ U → ∀ y, T.Adj w y → ∀ h : y ∈ ((U : Set Vx)ᶜ : Set Vx), (T.induce (U : Set Vx)ᶜ).Reachable ⟨u, hu⟩ ⟨y, h⟩) := by
    intro u hu w hw
    induction hw with
    | refl => exact ⟨fun _ => SimpleGraph.Reachable.refl _, fun h => absurd h ((cs u).1 hu)⟩
    | @tail x y _ hs ih =>
      obtain ⟨h1, h2, d, h3, h4⟩ := hs
      have hxy : T.Adj x y := ⟨d, h3, h4⟩
      constructor
      · intro hy
        by_cases hx : x ∈ U
        · exact ih.2 hx y hxy hy
        · exact (ih.1 ((cs x).2 hx)).trans (SimpleGraph.Adj.reachable (show T.Adj x y from hxy))
      · intro hy t hyt ht
        have yz : ¬ y.val < 450 := fun h => h2 (s1 y hy h)
        have xl := nb_lt yz hxy.symm
        have hx : x ∉ U := fun h => h1 (s1 x h xl)
        have r := ih.1 ((cs x).2 hx)
        rcases nbz yz hxy.symm hyt with e | e
        · subst e; exact r
        · exact r.trans (SimpleGraph.Adj.reachable (show T.Adj x t from e))
  have cc := card_filter_add_card_filter_not (s := C) (fun w => w ∈ U)
  have c3 : (C.filter (fun w => w ∈ U)).card ≤ 4 := by
    refine (card_le_card ?_).trans c2
    intro w hw; rw [mem_filter] at hw ⊢
    exact ⟨hw.2, fun h => nS v w hv (hC w hw.1) (s1 w hw.2 h)⟩
  rw [Fintype.card_fin]
  rcases (C.filter (fun w => ¬ w ∈ U)).eq_empty_or_nonempty with h0 | ⟨u, hu⟩
  · rw [h0, card_empty] at cc; omega
  · rw [mem_filter] at hu
    have hu' := (cs u).2 hu.2
    have h := hb ⟨u, hu'⟩
    rw [Nat.card_fin] at h
    have r : ∀ w ∈ C.filter (fun w => ¬ w ∈ U), ∃ h : w ∈ ((U : Set Vx)ᶜ : Set Vx), (T.induce (U : Set Vx)ᶜ).Reachable ⟨u, hu'⟩ ⟨w, h⟩ := by
      intro w hw; rw [mem_filter] at hw
      exact ⟨(cs w).2 hw.2, (key u hu' w ((sym _ _ (hC u hu.1)).trans (hC w hw.1))).1 _⟩
    let f : C.filter (fun w => ¬ w ∈ U) → {x : ((U : Set Vx)ᶜ : Set Vx) // (T.induce (U : Set Vx)ᶜ).Reachable ⟨u, hu'⟩ x} :=
      fun w => ⟨⟨w.1, (r w.1 w.2).choose⟩, (r w.1 w.2).choose_spec⟩
    have fi : Function.Injective f := by
      intro x y hxy; exact Subtype.ext (congrArg (fun x => x.1.1) hxy)
    have h1 := Nat.card_le_card_of_injective f fi
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h1
    omega

end TwoGeodesics

/-- Two shortest paths do not always give a balanced separator of a connected planar graph. -/
theorem two_geodesics_do_not_suffice : ¬ TwoGeodesics.Statement :=
  fun h => TwoGeodesics.no_separator (h 1346 TwoGeodesics.T TwoGeodesics.planar)
