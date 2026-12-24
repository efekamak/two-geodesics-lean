import TwoGeodesics.Abstract.Flux
/-!
# The abstract theorem

If deleting `S` left only small components, the triangles could be partitioned into classes with small weight and
borders inside `S` (`init`). In a partition with the fewest classes any two neighbouring classes have large total weight
(`merge`), so the classes form a star or a triangle. The bounds on fluxes exclude both (`main`).
-/
set_option linter.unusedSectionVars false
open Finset Relation
namespace Sep
variable {V D Fc : Type} [Fintype V] [Fintype D] [Fintype Fc] [DecidableEq V] [DecidableEq D] [DecidableEq Fc]
variable {m : PMap V D Fc} {N : ℕ} {K : ℕ → ℕ} {T0 : V → Prop}

theorem rtg_mono {α : Type*} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {a b : α} (hab : ReflTransGen r a b) :
    ReflTransGen p a b := by
  induction hab with
  | refl => exact .refl
  | tail _ h1 ih => exact ih.tail (h _ _ h1)

def aS (m : PMap V D Fc) (S : Finset V) (u v : V) : Prop := u ∉ S ∧ v ∉ S ∧ ∃ d, m.src d = u ∧ m.tgt d = v
def inF (m : PMap V D Fc) (v : V) (f : Fc) : Prop := ∃ d, m.src d = v ∧ m.fc d = f

theorem sameface {S : Finset V} {f : Fc} {v w : V} (hv : v ∉ S) (hw : w ∉ S) (h1 : inF m v f) (h2 : inF m w f) :
    ReflTransGen (aS m S) v w := by
  obtain ⟨d, rfl, hd⟩ := h1
  obtain ⟨e, rfl, he⟩ := h2
  rcases m.same d e (hd.trans he.symm) with h | h | h
  · rw [h]
  · refine ReflTransGen.single ⟨hv, hw, d, rfl, ?_⟩
    rw [h, m.src_ph]
  · refine ReflTransGen.single ⟨hv, hw, m.rv e, ?_, m.tgt_rv e⟩
    have h3 := m.src_ph (m.nx (m.rv (m.nx (m.rv d))))
    rw [m.ph3] at h3
    rw [m.src_rv, h, h3]

theorem inF_l (d : D) : inF m (m.src d) (m.fc d) := ⟨d, rfl, rfl⟩
theorem inF_r (d : D) : inF m (m.tgt d) (m.fc d) := ⟨m.nx (m.rv d), m.src_ph d, m.fc_ph d⟩

theorem init (S : Finset V) (hc : ∀ v, v ∉ S → ∀ C : Finset V, (∀ w ∈ C, ReflTransGen (aS m S) v w) → 2 * C.card ≤ Fintype.card V + 8) :
    ∃ κ : Fc → Fc, Good m S κ := by
  classical
  let r : Fc → Fc → Prop := fun f g => ∃ d, m.fc d = f ∧ m.fc (m.rv d) = g ∧ ¬ (m.src d ∈ S ∧ m.tgt d ∈ S)
  have rs : ∀ f g, r f g → r g f := by
    rintro f g ⟨d, h1, h2, h3⟩
    exact ⟨m.rv d, h2, by rw [m.rv_rv, h1], by rw [m.src_rv, m.tgt_rv]; tauto⟩
  have rs' : ∀ f g, ReflTransGen r f g → ReflTransGen r g f := by
    intro f g h; induction h with
    | refl => exact .refl
    | tail _ h ih => exact ReflTransGen.head (rs _ _ h) ih
  let s : Setoid Fc := ⟨ReflTransGen r, fun _ => .refl, fun h => rs' _ _ h, fun h h' => h.trans h'⟩
  let κ : Fc → Fc := fun f => (Quotient.mk s f).out
  have hκ : ∀ f g, κ f = κ g ↔ ReflTransGen r f g := by
    intro f g; constructor
    · intro h; exact Quotient.exact (Quotient.out_injective h)
    · intro h; exact congrArg Quotient.out (Quotient.sound (s := s) h)
  have key : ∀ f g, ReflTransGen r f g → ∀ v w, v ∉ S → w ∉ S → inF m v f → inF m w g → ReflTransGen (aS m S) v w := by
    intro f g h
    induction h using ReflTransGen.head_induction_on with
    | refl => intro v w hv hw h1 h2; exact sameface hv hw h1 h2
    | head h _ ih =>
      obtain ⟨d, rfl, rfl, h3⟩ := h
      intro v w hv hw h1 h2
      have e1 : inF m (m.src d) (m.fc (m.rv d)) := by have := inF_r (m := m) (m.rv d); rwa [m.tgt_rv] at this
      have e2 : inF m (m.tgt d) (m.fc (m.rv d)) := by have := inF_l (m := m) (m.rv d); rwa [m.src_rv] at this
      by_cases h4 : m.src d ∈ S
      · have h5 : m.tgt d ∉ S := fun h => h3 ⟨h4, h⟩
        exact (sameface hv h5 h1 (inF_r d)).trans (ih _ _ h5 hw e2 h2)
      · exact (sameface hv h4 h1 (inF_l d)).trans (ih _ _ h4 hw e1 h2)
  refine ⟨κ, ?_, ?_, ?_⟩
  · intro f g h
    refine rtg_mono ?_ ((hκ f g).1 h)
    rintro a b ⟨d, h1, h2, h3⟩
    exact ⟨d, h1, h2, (hκ a b).2 (.single ⟨d, h1, h2, h3⟩)⟩
  · intro d h
    by_contra hn
    exact h ((hκ _ _).2 (.single ⟨d, rfl, rfl, hn⟩))
  · intro i
    rcases (univ.filter (fun v => v ∉ S ∧ κ (m.fv v) = i)).eq_empty_or_nonempty with h | ⟨v, hv⟩
    · rw [h]; simp
    · simp only [mem_filter, mem_univ, true_and] at hv
      apply hc v hv.1
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      exact key _ _ ((hκ _ _).1 (hv.2.trans hw.2.symm)) v w hv.1 hw.1 (m.fv_ok v) (m.fv_ok w)

theorem merge {S : Finset V} {κ : Fc → Fc} (h : Good m S κ) (d : D) (hd : κ (m.fc d) ≠ κ (m.fc (m.rv d)))
    (hw : 2 * ((univ.filter (fun v => v ∉ S ∧ κ (m.fv v) = κ (m.fc d))).card +
      (univ.filter (fun v => v ∉ S ∧ κ (m.fv v) = κ (m.fc (m.rv d)))).card) ≤ Fintype.card V + 8) :
    ∃ κ', Good m S κ' ∧ (lab κ').card < (lab κ).card := by
  classical
  generalize ha : m.fc d = a at *
  generalize hb : m.fc (m.rv d) = b at *
  let κ' : Fc → Fc := fun f => if κ f = κ a then κ b else κ f
  have hk : ∀ f g, κ f = κ g → κ' f = κ' g := by intro f g e; simp only [κ', e]
  have ka : κ' a = κ b := by simp [κ']
  have kb : κ' b = κ b := by simp [κ']
  refine ⟨κ', ⟨?_, ?_, ?_⟩, ?_⟩
  · have mono : ∀ f g, κ f = κ g → ReflTransGen (fun f g => ∃ d, m.fc d = f ∧ m.fc (m.rv d) = g ∧ κ' f = κ' g) f g := by
      intro f g e
      refine rtg_mono ?_ (h.con f g e)
      rintro x y ⟨d, h1, h2, h3⟩; exact ⟨d, h1, h2, hk _ _ h3⟩
    have ab : ReflTransGen (fun f g => ∃ d, m.fc d = f ∧ m.fc (m.rv d) = g ∧ κ' f = κ' g) a b :=
      .single ⟨d, ha, hb, ka.trans kb.symm⟩
    have ba : ReflTransGen (fun f g => ∃ d, m.fc d = f ∧ m.fc (m.rv d) = g ∧ κ' f = κ' g) b a :=
      .single ⟨m.rv d, hb, by rw [m.rv_rv, ha], kb.trans ka.symm⟩
    intro f g e
    by_cases h1 : κ f = κ a <;> by_cases h2 : κ g = κ a
    · exact mono f g (h1.trans h2.symm)
    · have : κ b = κ g := by simpa [κ', h1, h2] using e
      exact (mono f a h1).trans (ab.trans (mono b g this))
    · have : κ f = κ b := by simpa [κ', h1, h2] using e
      exact (mono f b this).trans (ba.trans (mono a g h2.symm))
    · exact mono f g (by simpa [κ', h1, h2] using e)
  · intro e he; exact h.bd e (fun h => he (hk _ _ h))
  · intro i
    by_cases hi : i = κ b
    · refine le_trans ?_ hw
      refine Nat.mul_le_mul_left 2 (le_trans (card_le_card ?_) (card_union_le _ _))
      intro v hv
      simp only [mem_filter, mem_univ, true_and, mem_union, κ'] at hv ⊢
      by_cases h1 : κ (m.fv v) = κ a
      · exact Or.inl ⟨hv.1, h1⟩
      · right; refine ⟨hv.1, ?_⟩; have := hv.2; rw [ite_eq_right h1, hi] at this; exact this
    · refine le_trans (Nat.mul_le_mul_left 2 (card_le_card ?_)) (h.wt i)
      intro v hv
      simp only [mem_filter, mem_univ, true_and, κ'] at hv ⊢
      refine ⟨hv.1, ?_⟩
      by_cases h1 : κ (m.fv v) = κ a
      · have := hv.2; rw [ite_eq_left h1] at this; exact absurd this.symm hi
      · have := hv.2; rwa [ite_eq_right h1] at this
  · apply card_lt_card
    rw [ssubset_iff_of_subset]
    · refine ⟨κ a, by simp [lab], ?_⟩
      simp only [lab, mem_image, mem_univ, true_and, not_exists, κ']
      intro f hf
      by_cases h1 : κ f = κ a
      · rw [ite_eq_left h1] at hf; exact hd hf.symm
      · rw [ite_eq_right h1] at hf; exact h1 hf
    · intro i hi
      simp only [lab, mem_image, mem_univ, true_and, κ'] at hi ⊢
      obtain ⟨f, hf⟩ := hi
      by_cases h1 : κ f = κ a
      · exact ⟨b, by rw [ite_eq_left h1] at hf; exact hf⟩
      · exact ⟨f, by rw [ite_eq_right h1] at hf; exact hf⟩

theorem sum_K (t : Tab m N K T0) (s : Finset Fc) (a : Fc → ℕ) (h : ∑ i ∈ s, a i ≤ 29) : ∑ i ∈ s, K (a i) ≤ K (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi] at h ⊢; rw [sum_insert hi]
    exact (Nat.add_le_add_left (ih (by omega)) _).trans (t.sup _ _ h)

/-- No set of at most 30 vertices leaves only components with at most `(N + 8) / 2` vertices. -/
theorem main (t : Tab m N K T0) (S : Finset V) (hS : S.card ≤ 30) (hS0 : S.Nonempty) (hST : ∀ v ∈ S, T0 v)
    (hc : ∀ v, v ∉ S → ∀ C : Finset V, (∀ w ∈ C, ReflTransGen (aS m S) v w) → 2 * C.card ≤ Fintype.card V + 8) : False := by
  classical
  obtain ⟨κ0, h0⟩ := init S hc
  obtain ⟨κ, hg', hmin'⟩ := Finset.exists_min_image (univ.filter (fun κ => Good m S κ)) (fun κ => (lab κ).card)
    ⟨κ0, by simpa using h0⟩
  have hg : Good m S κ := by simpa using hg'
  have hmin : ∀ κ', Good m S κ' → (lab κ).card ≤ (lab κ').card := fun κ' h => hmin' κ' (by simpa using h)
  let w : Fc → ℕ := fun i => (univ.filter (fun v => v ∉ S ∧ κ (m.fv v) = i)).card
  let om : Fc → ℕ := fun i => (univ.filter (fun v => κ (m.fv v) = i)).card
  let l : Fc → ℕ := fun i => (Bd m κ i).card
  have hN := t.hN; have K29 := t.K29
  have wom : ∀ i, w i ≤ om i := fun i => card_le_card (by intro v; simp only [mem_filter]; tauto)
  have omw : ∀ i, 2 * om i ≤ N + 68 := by
    intro i
    have h1 : om i ≤ w i + S.card := by
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro v hv; simp only [mem_filter, mem_univ, true_and, mem_union] at hv ⊢; tauto
    have h2 : 2 * w i ≤ Fintype.card V + 8 := hg.wt i
    omega
  have adj : ∀ d, κ (m.fc d) ≠ κ (m.fc (m.rv d)) → N + 8 < 2 * (w (κ (m.fc d)) + w (κ (m.fc (m.rv d)))) := by
    intro d hd
    by_contra hn
    obtain ⟨κ', h1, h2⟩ := merge hg d hd (by simp only [w] at hn; omega)
    exact absurd (hmin κ' h1) (by omega)
  have omsum : ∑ i ∈ lab κ, om i = N := by
    rw [hN]; exact (card_eq_sum_card_fiberwise (s := univ) (f := fun v => κ (m.fv v)) (t := lab κ) (by intro v _; simp [lab])).symm
  have lsum : ∑ i ∈ lab κ, l i = (Y m κ).card := by
    rw [card_eq_sum_card_fiberwise (s := Y m κ) (f := fun d => κ (m.fc d)) (t := lab κ) (by intro v _; simp [lab])]
    apply sum_congr rfl; intro i _; simp only [l, Bd, Y, filter_filter]
    congr 1; ext d; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨by rw [h.1]; exact h.2.symm, h.1⟩, fun h => ⟨h.2, by rw [← h.2]; exact h.1.symm⟩⟩
  have small : ∀ i, l i ≤ 30 → om i ≤ K (l i - 1) := by
    intro i hi
    obtain ⟨x, hx1, hx2⟩ := circ t (Bd m κ i) hi (fun d hd => by
      simp only [Bd, mem_filter, mem_univ, true_and] at hd
      exact hST _ (hg.bd d (by rw [hd.1]; exact hd.2.symm)).1) (bal κ i)
    rw [flux t κ i] at hx2
    have h1 : K (l i - 1) ≤ K 29 := t.mono (by omega) le_rfl
    have h2 := omw i
    have h3 : ((om i : ℤ) : ZMod N) = (x : ZMod N) := by push_cast; exact hx2
    have h4 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h3
    have h5 : |x| ≤ (K (l i - 1) : ℤ) := hx1
    have h6 := abs_le.1 h5
    have h7 : x - om i = 0 := Int.eq_zero_of_abs_lt_dvd h4 (by rw [abs_lt]; constructor <;> omega)
    omega
  have F2 : 2 ≤ (lab κ).card := by
    by_contra hn
    have h1 : ∑ i ∈ lab κ, 2 * om i ≤ (lab κ).card * (N + 68) := by
      rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ (fun i _ => omw i)
    rw [← mul_sum, omsum] at h1
    have h2 : (lab κ).card * (N + 68) ≤ 1 * (N + 68) := Nat.mul_le_mul_right _ (by omega)
    omega
  have lpos : ∀ i ∈ lab κ, 1 ≤ l i := by
    intro i hi
    by_contra hn
    have he : Bd m κ i = ∅ := card_eq_zero.1 (by simp only [l] at hn; omega)
    obtain ⟨f, hf⟩ : ∃ f, κ f = i := by simpa [lab] using hi
    have := m.dconn (fun f => κ f = i) ⟨f, hf⟩ (by
      intro d hd; by_contra h
      have : d ∈ Bd m κ i := by simp only [Bd, mem_filter, mem_univ, true_and]; exact ⟨hd, h⟩
      rw [he] at this; simp at this)
    have h3 : lab κ ⊆ {i} := by intro j hj; simp only [lab, mem_image, mem_univ, true_and] at hj; obtain ⟨g, rfl⟩ := hj; simp [this g]
    have := card_le_card h3; simp at this; omega
  have cnt := count m hg hS0
  have ylab : ∀ f, κ f ∈ lab κ := fun f => by simp [lab]
  by_cases star : ∃ o ∈ lab κ, ∀ d ∈ Y m κ, κ (m.fc d) = o ∨ κ (m.fc (m.rv d)) = o
  · obtain ⟨o, ho, hstar⟩ := star
    have e1 : ∑ i ∈ (lab κ).erase o, l i = ((Y m κ).filter (fun d => κ (m.fc d) ≠ o)).card := by
      rw [card_eq_sum_card_fiberwise (f := fun d => κ (m.fc d)) (t := (lab κ).erase o)
        (by intro d hd; simp only [coe_filter, Set.mem_ofPred_eq] at hd; simp [hd.2, ylab])]
      apply sum_congr rfl; intro i hi; simp only [l, Bd, Y, filter_filter]
      have hio := (mem_erase.1 hi).1
      congr 1; ext d; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨⟨by rw [h]; exact h'.symm, by rw [h]; exact hio⟩, h⟩
      · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h', by rw [← h']; exact h.symm⟩
    have e2 : ((Y m κ).filter (fun d => κ (m.fc d) ≠ o)).card ≤ ((Y m κ).filter (fun d => ¬ κ (m.fc d) ≠ o)).card := by
      apply card_le_card_of_injOn m.rv
      · intro d hd
        simp only [coe_filter, Set.mem_ofPred_eq] at hd ⊢
        have := (hstar d hd.1).resolve_left hd.2
        refine ⟨?_, by rw [this]; simp⟩
        have h1 := hd.1; simp only [Y, mem_filter, mem_univ, true_and, m.rv_rv] at h1 ⊢; exact h1.symm
      · intro a _ b _ h; rw [← m.rv_rv a, h, m.rv_rv]
    have e3 := card_filter_add_card_filter_not (s := Y m κ) (fun d => κ (m.fc d) ≠ o)
    have e4 : ∑ i ∈ (lab κ).erase o, (l i - 1) + ((lab κ).erase o).card = ∑ i ∈ (lab κ).erase o, l i := by
      rw [card_eq_sum_ones, ← sum_add_distrib]
      apply sum_congr rfl; intro i hi; have := lpos i (mem_erase.1 hi).2; omega
    have e5 := card_erase_of_mem ho
    have e6 : ∑ i ∈ (lab κ).erase o, (l i - 1) ≤ 29 := by omega
    have e7 : ∑ i ∈ (lab κ).erase o, om i ≤ ∑ i ∈ (lab κ).erase o, K (l i - 1) := by
      apply sum_le_sum; intro i hi
      apply small
      have : l i - 1 ≤ ∑ i ∈ (lab κ).erase o, (l i - 1) := single_le_sum (f := fun i => l i - 1) (fun _ _ => Nat.zero_le _) hi
      omega
    have e8 := sum_K t _ (fun i => l i - 1) e6
    have e9 := t.mono e6 le_rfl
    have e10 := add_sum_erase _ om ho
    have e11 := omw o
    omega
  · push Not at star
    have inter : ∀ d ∈ Y m κ, ∀ e ∈ Y m κ, κ (m.fc e) = κ (m.fc d) ∨ κ (m.fc e) = κ (m.fc (m.rv d)) ∨
        κ (m.fc (m.rv e)) = κ (m.fc d) ∨ κ (m.fc (m.rv e)) = κ (m.fc (m.rv d)) := by
      intro d hd e he
      by_contra hn; push Not at hn
      have hd' : κ (m.fc d) ≠ κ (m.fc (m.rv d)) := by simpa [Y] using hd
      have he' : κ (m.fc e) ≠ κ (m.fc (m.rv e)) := by simpa [Y] using he
      have h1 := adj d hd'; have h2 := adj e he'
      have h3 : ({κ (m.fc e), κ (m.fc (m.rv e)), κ (m.fc d), κ (m.fc (m.rv d))} : Finset Fc) ⊆ lab κ := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> exact ylab _
      have h4 := sum_le_sum_of_subset (f := om) h3
      rw [omsum, sum_insert (by simp; tauto), sum_insert (by simp; tauto), sum_insert (by simpa using hd'), sum_singleton] at h4
      have a1 := wom (κ (m.fc e)); have a2 := wom (κ (m.fc (m.rv e))); have a3 := wom (κ (m.fc d)); have a4 := wom (κ (m.fc (m.rv d)))
      omega
    obtain ⟨i0, hi0⟩ : (lab κ).Nonempty := card_pos.1 (by omega)
    obtain ⟨d1, y1, _, _⟩ := star i0 hi0
    obtain ⟨d2, y2, n1, n2⟩ := star _ (ylab (m.fc d1))
    obtain ⟨d3, y3, n3, n4⟩ := star _ (ylab (m.fc (m.rv d1)))
    have i12 := inter d1 y1 d2 y2; have i13 := inter d1 y1 d3 y3; have i23 := inter d2 y2 d3 y3
    have y1' : κ (m.fc d1) ≠ κ (m.fc (m.rv d1)) := by simpa [Y] using y1
    have y2' : κ (m.fc d2) ≠ κ (m.fc (m.rv d2)) := by simpa [Y] using y2
    have y3' : κ (m.fc d3) ≠ κ (m.fc (m.rv d3)) := by simpa [Y] using y3
    generalize ha : κ (m.fc d1) = a at *
    generalize hb : κ (m.fc (m.rv d1)) = b at *
    obtain ⟨c, hcl, hca, hcb, P2, P3⟩ : ∃ c, c ∈ lab κ ∧ c ≠ a ∧ c ≠ b ∧
        ((κ (m.fc d2) = b ∧ κ (m.fc (m.rv d2)) = c) ∨ (κ (m.fc d2) = c ∧ κ (m.fc (m.rv d2)) = b)) ∧
        ((κ (m.fc d3) = a ∧ κ (m.fc (m.rv d3)) = c) ∨ (κ (m.fc d3) = c ∧ κ (m.fc (m.rv d3)) = a)) := by
      by_cases q : κ (m.fc d2) = b
      · refine ⟨κ (m.fc (m.rv d2)), ylab _, n2, fun h => y2' (q.trans h.symm), Or.inl ⟨q, rfl⟩, ?_⟩
        grind
      · refine ⟨κ (m.fc d2), ylab _, n1, q, Or.inr ⟨rfl, ?_⟩, ?_⟩ <;> grind
    have al : a ∈ lab κ := ha ▸ ylab _
    have bl : b ∈ lab κ := hb ▸ ylab _
    have three : lab κ = {a, b, c} := by
      apply Subset.antisymm
      · intro i hi
        have := lpos i hi
        obtain ⟨d, hd⟩ : (Bd m κ i).Nonempty := card_pos.1 this
        simp only [Bd, mem_filter, mem_univ, true_and] at hd
        have yd : d ∈ Y m κ := by simp only [Y, mem_filter, mem_univ, true_and]; rw [hd.1]; exact hd.2.symm
        have j1 := inter d1 y1 d yd; have j2 := inter d2 y2 d yd; have j3 := inter d3 y3 d yd
        rw [ha, hb] at j1
        simp only [mem_insert, mem_singleton]
        grind
      · intro i hi; simp only [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl | rfl <;> assumption
    have dis1 : a ∉ ({b, c} : Finset Fc) := by simp only [mem_insert, mem_singleton]; grind
    have dis2 : b ∉ ({c} : Finset Fc) := by simp only [mem_singleton]; grind
    have c3 : (lab κ).card = 3 := by rw [three, card_insert_of_notMem dis1, card_insert_of_notMem dis2, card_singleton]
    rw [three, sum_insert dis1, sum_insert dis2, sum_singleton] at omsum lsum
    have la := lpos a al; have lb := lpos b bl; have lc := lpos c hcl
    have oa := omw a; have ob := omw b; have oc := omw c
    have two : ∀ i j, l i ≤ 30 → l j ≤ 30 → (l i - 1) + (l j - 1) ≤ 29 → om i + om j ≤ K 29 := by
      intro i j h1 h2 h3
      have := small i h1; have := small j h2; have := t.sup _ _ h3; have := t.mono h3 le_rfl; omega
    by_cases qa : l a ≤ 30 <;> by_cases qb : l b ≤ 30 <;> by_cases qc : l c ≤ 30
    · have := small a qa; have := small b qb; have := small c qc
      have := t.K3 (l a - 1) (l b - 1) (l c - 1) (by omega) (by omega) (by omega) (by omega)
      omega
    · have := two a b qa qb (by omega); omega
    · have := two a c qa qc (by omega); omega
    · omega
    · have := two b c qb qc (by omega); omega
    · omega
    · omega
    · omega

end Sep
