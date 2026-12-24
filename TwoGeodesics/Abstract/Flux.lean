import TwoGeodesics.Abstract.Counting
/-!
# Fluxes of closed walks and of contours

A set of at most 30 darts that enters and leaves every vertex equally often splits into closed walks, so its flux obeys
the same bound as a single closed walk (`circ`). The contour of a class of triangles is such a set, and its flux is the
number of vertices assigned to the class (`flux`).
-/
set_option linter.unusedSectionVars false
open Finset Relation
namespace Sep
variable {V D Fc : Type} [Fintype V] [Fintype D] [Fintype Fc] [DecidableEq V] [DecidableEq D] [DecidableEq Fc]
variable (m : PMap V D Fc)

/-- Flux and table of closed walks: the flux of a closed walk of length `l ≤ 30` lies in `[-K (l-1), K (l-1)]` modulo `N`. -/
structure Tab (N : ℕ) (K : ℕ → ℕ) (T0 : V → Prop) where
  b : D → ZMod N
  b_rv : ∀ d, b (m.rv d) = - b d
  b_face : ∀ f, ∑ d ∈ univ.filter (fun d => m.fc d = f), b d = ((univ.filter (fun v => m.fv v = f)).card : ZMod N)
  hN : N = Fintype.card V
  sup : ∀ a b, a + b ≤ 29 → K a + K b ≤ K (a + b)
  K29 : 2 * K 29 + 68 < N
  K3 : ∀ a b c, a ≤ 29 → b ≤ 29 → c ≤ 29 → a + b + c ≤ 59 → K a + K b + K c < N
  tab : ∀ (l : ℕ) (g : ℕ → D), 1 ≤ l → l ≤ 30 → (∀ i, T0 (m.src (g i))) → (∀ i, m.src (g (i + 1)) = m.tgt (g i)) → m.src (g l) = m.src (g 0) →
    ∃ x : ℤ, |x| ≤ K (l - 1) ∧ ∑ i ∈ range l, b (g i) = (x : ZMod N)

variable {m} {N : ℕ} {K : ℕ → ℕ} {T0 : V → Prop}

theorem Tab.mono (t : Tab m N K T0) {a b : ℕ} (h : a ≤ b) (hb : b ≤ 29) : K a ≤ K b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  have := t.sup a c hb; omega

theorem circ_perm (t : Tab m N K T0) (σ : Equiv.Perm D) : ∀ (n : ℕ) (B : Finset D), B.card = n → n ≤ 30 →
    (∀ d ∈ B, T0 (m.src d)) → (∀ d ∈ B, σ d ∈ B) → (∀ d ∈ B, m.src (σ d) = m.tgt d) →
    ∃ x : ℤ, |x| ≤ K (n - 1) ∧ ∑ d ∈ B, t.b d = (x : ZMod N) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hB hn hT hσ hs
  rcases B.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
  · exact ⟨0, by simp, by simp⟩
  let l := Function.minimalPeriod σ d
  have hl : 0 < l := Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts d)
  have it : ∀ i, σ^[i] d ∈ B := by
    intro i; induction i with
    | zero => exact hd
    | succ i h => rw [Function.iterate_succ_apply']; exact hσ _ h
  have per : σ^[l] d = d := Function.iterate_minimalPeriod
  let O := (range l).image (fun i => σ^[i] d)
  have inj : Set.InjOn (fun i => σ^[i] d) (range l : Finset ℕ) := by
    have := Function.iterate_injOn_Iio_minimalPeriod (f := σ) (x := d)
    intro a ha b hb hab
    exact this (by simpa using ha) (by simpa using hb) hab
  have Oc : O.card = l := by rw [card_image_of_injOn inj, card_range]
  have OB : O ⊆ B := by intro y hy; obtain ⟨i, _, rfl⟩ := mem_image.1 hy; exact it i
  have lB : l ≤ n := by rw [← Oc, ← hB]; exact card_le_card OB
  have Os : ∑ d ∈ O, t.b d = ∑ i ∈ range l, t.b (σ^[i] d) := sum_image inj
  obtain ⟨x, hx1, hx2⟩ := t.tab l (fun i => σ^[i] d) hl (by omega) (fun i => hT _ (it i))
    (by intro i; simp only [Function.iterate_succ_apply']; exact hs _ (it i)) (by simp only [per]; rfl)
  have hB' : (B \ O).card = n - l := by rw [card_sdiff_of_subset OB, hB, Oc]
  obtain ⟨y, hy1, hy2⟩ := ih (n - l) (by omega) (B \ O) hB' (by omega) (fun e he => hT e (mem_sdiff.1 he).1)
    (by
      intro e he
      rw [mem_sdiff] at he ⊢
      refine ⟨hσ e he.1, fun h => he.2 ?_⟩
      obtain ⟨i, hi, h⟩ := mem_image.1 h
      rcases i with _ | i
      · refine mem_image.2 ⟨l - 1, by simp; omega, σ.injective ?_⟩
        simp only [← Function.iterate_succ_apply' (f := σ)]
        rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hl, per]; simpa using h
      · refine mem_image.2 ⟨i, by simp at hi ⊢; omega, σ.injective ?_⟩
        simp only [Function.iterate_succ_apply'] at h; exact h)
    (fun e he => hs e (mem_sdiff.1 he).1)
  refine ⟨x + y, ?_, ?_⟩
  · refine (abs_add_le x y).trans ?_
    by_cases h : n - l = 0
    · have : B \ O = ∅ := by rw [← card_eq_zero, hB', h]
      have e : n = l := by omega
      rw [h] at hy1
      have h0 : K (0 - 1) + K (l - 1) ≤ K (n - 1) := by
        have := t.sup 0 (l - 1) (by omega); rw [e]; simpa using this
      push_cast at *; omega
    · have h1 := t.sup (l - 1) (n - l - 1) (by omega)
      have h2 : K (l - 1 + (n - l - 1)) ≤ K (n - 1) := t.mono (by omega) (by omega)
      push_cast at *; omega
  · rw [← sum_sdiff OB, hy2, Os, hx2]; push_cast; ring

theorem circ (t : Tab m N K T0) (B : Finset D) (hB : B.card ≤ 30) (hT : ∀ d ∈ B, T0 (m.src d))
    (bal : ∀ v, (B.filter (fun d => m.tgt d = v)).card = (B.filter (fun d => m.src d = v)).card) :
    ∃ x : ℤ, |x| ≤ K (B.card - 1) ∧ ∑ d ∈ B, t.b d = (x : ZMod N) := by
  classical
  have hg : ∀ v, ∃ g : D → D, (∀ d ∈ B, m.tgt d = v → g d ∈ B ∧ m.src (g d) = v) ∧
      (∀ d ∈ B, m.tgt d = v → ∀ e ∈ B, m.tgt e = v → g d = g e → d = e) := by
    intro v
    let e := Finset.equivOfCardEq (bal v)
    refine ⟨fun d => if h : d ∈ B.filter (fun d => m.tgt d = v) then (e ⟨d, h⟩).1 else d, ?_, ?_⟩
    · intro d hd hv
      have h : d ∈ B.filter (fun d => m.tgt d = v) := mem_filter.2 ⟨hd, hv⟩
      simp only [h, dite_true]
      exact mem_filter.1 (e ⟨d, h⟩).2
    · intro d hd hv d' hd' hv' hh
      have h : d ∈ B.filter (fun d => m.tgt d = v) := mem_filter.2 ⟨hd, hv⟩
      have h' : d' ∈ B.filter (fun d => m.tgt d = v) := mem_filter.2 ⟨hd', hv'⟩
      simp only [h, h', dite_true] at hh
      exact congrArg Subtype.val (e.injective (Subtype.ext hh))
  choose g hg1 hg2 using hg
  let π : {d // d ∈ B} → {d // d ∈ B} := fun d => ⟨g (m.tgt d.1) d.1, (hg1 _ d.1 d.2 rfl).1⟩
  have πi : Function.Injective π := by
    rintro ⟨d, hd⟩ ⟨e, he⟩ h
    have h1 : g (m.tgt d) d = g (m.tgt e) e := congrArg Subtype.val h
    have h2 := (hg1 _ d hd rfl).2; have h3 := (hg1 _ e he rfl).2
    have h4 : m.tgt d = m.tgt e := by rw [← h2, h1, h3]
    rw [← h4] at h1
    exact Subtype.ext (hg2 _ d hd rfl e he h4.symm h1)
  let σ : Equiv.Perm D := Equiv.Perm.ofSubtype (Equiv.ofBijective π (Finite.injective_iff_bijective.1 πi))
  have σa : ∀ d (hd : d ∈ B), σ d = g (m.tgt d) d := by
    intro d hd; exact Equiv.Perm.ofSubtype_apply_of_mem _ hd
  exact circ_perm t σ B.card B rfl hB hT (fun d hd => by rw [σa d hd]; exact (hg1 _ d hd rfl).1)
    (fun d hd => by rw [σa d hd]; exact (hg1 _ d hd rfl).2)

/-- Contour of class `i`. -/
def Bd (m : PMap V D Fc) (κ : Fc → Fc) (i : Fc) : Finset D :=
  univ.filter (fun d => κ (m.fc d) = i ∧ κ (m.fc (m.rv d)) ≠ i)

theorem fc_nx (e : D) : m.fc (m.nx e) = m.fc (m.rv e) := by
  have := m.fc_ph (m.rv e); rwa [m.rv_rv] at this

theorem bal (κ : Fc → Fc) (i : Fc) (v : V) : ((Bd m κ i).filter (fun d => m.tgt d = v)).card
    = ((Bd m κ i).filter (fun d => m.src d = v)).card := by
  let P : D → Prop := fun d => κ (m.fc d) = i
  have h1 : ((Bd m κ i).filter (fun d => m.tgt d = v)).card =
      (univ.filter (fun e => m.src e = v ∧ P (m.nx e) ∧ ¬ P e)).card := by
    apply card_bij (fun d _ => m.rv d)
    · intro d hd; simp only [Bd, mem_filter, mem_univ, true_and, P] at hd ⊢
      rw [m.src_rv, fc_nx, m.rv_rv]; tauto
    · intro a _ b _ h; rw [← m.rv_rv a, h, m.rv_rv]
    · intro e he; refine ⟨m.rv e, ?_, m.rv_rv e⟩
      simp only [Bd, mem_filter, mem_univ, true_and, P] at he ⊢
      rw [m.tgt_rv, m.rv_rv, ← fc_nx]; tauto
  have h2 : (Bd m κ i).filter (fun d => m.src d = v) = univ.filter (fun e => m.src e = v ∧ P e ∧ ¬ P (m.nx e)) := by
    ext d; simp only [Bd, mem_filter, mem_univ, true_and, P, fc_nx]; tauto
  have h3 : (univ.filter (fun e => m.src e = v ∧ P (m.nx e))).card = (univ.filter (fun e => m.src e = v ∧ P e)).card := by
    apply card_bij (fun d _ => m.nx d)
    · intro d hd; simp only [mem_filter, mem_univ, true_and] at hd ⊢; rw [m.src_nx]; exact hd
    · intro a _ b _ h; exact m.nx.injective h
    · intro e he; refine ⟨m.nx.symm e, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at he ⊢
      have := m.src_nx (m.nx.symm e); rw [Equiv.apply_symm_apply] at this ⊢; rw [← this]; exact he
  have s1 := card_filter_add_card_filter_not (s := univ.filter (fun e => m.src e = v ∧ P (m.nx e))) (fun e => P e)
  have s2 := card_filter_add_card_filter_not (s := univ.filter (fun e => m.src e = v ∧ P e)) (fun e => P (m.nx e))
  rw [filter_filter, filter_filter] at s1 s2
  have e1 : univ.filter (fun e => (m.src e = v ∧ P (m.nx e)) ∧ P e) = univ.filter (fun e => (m.src e = v ∧ P e) ∧ P (m.nx e)) := by
    ext; simp only [mem_filter]; tauto
  simp only [and_assoc] at s1 s2 e1
  rw [h1, h2]; rw [e1] at s1; omega

theorem flux (t : Tab m N K T0) (κ : Fc → Fc) (i : Fc) :
    ∑ d ∈ Bd m κ i, t.b d = ((univ.filter (fun v => κ (m.fv v) = i)).card : ZMod N) := by
  have h1 : ∑ d ∈ univ.filter (fun d => κ (m.fc d) = i), t.b d = ((univ.filter (fun v => κ (m.fv v) = i)).card : ZMod N) := by
    have a1 := sum_fiberwise_of_maps_to (s := univ.filter (fun d => κ (m.fc d) = i)) (t := univ.filter (fun f => κ f = i))
      (g := m.fc) (by intro d hd; simpa using hd) t.b
    have a2 := card_eq_sum_card_fiberwise (s := univ.filter (fun v => κ (m.fv v) = i)) (t := univ.filter (fun f => κ f = i))
      (f := m.fv) (by intro d hd; simpa using hd)
    rw [← a1, a2, Nat.cast_sum]
    apply sum_congr rfl
    intro f hf
    have hf' : κ f = i := by simpa using hf
    have e1 : univ.filter (fun d => κ (m.fc d) = i ∧ m.fc d = f) = univ.filter (fun d => m.fc d = f) := by
      ext d; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hf', h⟩⟩
    have e2 : univ.filter (fun v => κ (m.fv v) = i ∧ m.fv v = f) = univ.filter (fun v => m.fv v = f) := by
      ext d; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hf', h⟩⟩
    rw [filter_filter, filter_filter, e1, e2, t.b_face f]
  have h2 : ∑ d ∈ univ.filter (fun d => κ (m.fc d) = i ∧ κ (m.fc (m.rv d)) = i), t.b d = 0 := by
    apply sum_involution (fun d _ => m.rv d)
    · intro d _; rw [t.b_rv]; ring
    · intro d _ _ h; exact m.ne d (by have := m.src_rv d; rw [h] at this; exact this)
    · intro d hd; simp only [mem_filter, mem_univ, true_and, m.rv_rv] at hd ⊢; exact hd.symm
    · intro d _; exact m.rv_rv d
  have h3 := sum_filter_add_sum_filter_not (univ.filter (fun d => κ (m.fc d) = i)) (fun d => κ (m.fc (m.rv d)) = i) t.b
  rw [filter_filter, filter_filter, h2, zero_add, h1] at h3
  exact h3
end Sep
