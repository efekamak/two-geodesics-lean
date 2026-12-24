import TwoGeodesics.Graph
import TwoGeodesics.WalkTable
import TwoGeodesics.Abstract.Main
/-!
# The graph satisfies the hypotheses of the abstract theorem
-/
namespace TwoGeodesics
open Finset Relation

def ph (d : Dt) : Dt := nx (rv d)
def dw (v : Vx) : Dt := fn 8064 dW v
def qd (f : Fin 2688) : Dt := fn 8064 dQ f
def Xv (d : Dt) : ℕ := get dX d
def ind (d : Dt) : ℕ := if dw (src d) = d then 1 else 0

theorem ph3 : ∀ d, ph (ph (ph d)) = d := finAll _ 13 (by norm_num) (by decide +kernel)
theorem face3 : ∀ d, d = bf (fc d) ∨ d = ph (bf (fc d)) ∨ d = ph (ph (bf (fc d))) := finAll _ 13 (by norm_num) (by decide +kernel)
theorem src_dw : ∀ v, src (dw v) = v := finAll _ 13 (by norm_num) (by decide +kernel)
theorem qd_ok : ∀ f, fc (qd f) = f ∧ (f = 0 ∨ get dU (fc (rv (qd f))) < get dU f) := finAll _ 13 (by norm_num) (by decide +kernel)
theorem X_rv : ∀ d, (Xv d + Xv (rv d)) % 1346 = 0 := finAll _ 13 (by norm_num) (by decide +kernel)
theorem X_face : ∀ f : Fin 2688, bf f ≠ ph (bf f) ∧ bf f ≠ ph (ph (bf f)) ∧ ph (bf f) ≠ ph (ph (bf f)) ∧
    (Xv (bf f) + (Xv (ph (bf f)) + Xv (ph (ph (bf f))))) % 1346 = (ind (bf f) + (ind (ph (bf f)) + ind (ph (ph (bf f))))) % 1346 :=
  finAll _ 13 (by norm_num) (by decide +kernel)
theorem X_lt : ∀ d : Dt, get dX d < 1346 := finAll _ 13 (by norm_num) (by decide +kernel)
theorem deg_ok : ∀ v : Vx, get dB v + get dD v ≤ 8064 := finAll _ 13 (by norm_num) (by decide +kernel)
theorem pos_ok : ∀ d : Dt, ((src d).val < 450 ∧ (tgt d).val < 450) → get dB (src d) ≤ d ∧ (d : ℕ) < get dB (src d) + get dD (src d) := finAll _ 13 (by norm_num) (by decide +kernel)
theorem dD_lt : dD < 2 ^ (14 * 1346) := by decide +kernel

theorem fc_bf_ph (f : Fin 2688) : fc (ph (bf f)) = f ∧ fc (ph (ph (bf f))) = f := by
  constructor
  · exact (fc_ok _).trans (fc_bf f)
  · exact (fc_ok _).trans ((fc_ok _).trans (fc_bf f))

theorem same (d e : Dt) (h : fc d = fc e) : e = d ∨ e = ph d ∨ e = ph (ph d) := by
  have h1 := face3 d; have h2 := face3 e
  rw [← h] at h2
  have h3 := ph3 (bf (fc d)); 
  generalize bf (fc d) = x at h1 h2 h3
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> subst h1 <;> subst h2 <;> simp [ph3]

theorem conn' (A : Vx → Prop) (h1 : ∃ v, A v) (h2 : ∀ d, A (src d) → A (tgt d)) (v : Vx) : A v := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨p, hp⟩ := short_walk u v
  clear hp
  induction p with
  | nil => exact hu
  | cons h _ ih => obtain ⟨d, rfl, rfl⟩ := h; exact ih (h2 d hu)

theorem dconn' (A : Fin 2688 → Prop) (h1 : ∃ f, A f) (h2 : ∀ d, A (fc d) → A (fc (rv d))) (f : Fin 2688) : A f := by
  have key : ∀ (n : ℕ) (f : Fin 2688), get dU f = n → (A f ↔ A 0) := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f hf
      obtain ⟨a, b | b⟩ := qd_ok f
      · rw [b]
      · have h3 := ih _ (hf ▸ b) _ rfl
        rw [← h3]
        constructor
        · intro h; exact h2 _ (by rwa [a])
        · intro h; have := h2 _ h; rwa [rv_rv, a] at this
  obtain ⟨g, hg⟩ := h1
  exact (key _ f rfl).2 ((key _ g rfl).1 hg)

def mp : Sep.PMap Vx Dt (Fin 2688) where
  src := src
  tgt := tgt
  rv := rv
  nx := nxP
  fc := fc
  fv := fun v => fc (dw v)
  src_rv := src_rv
  tgt_rv := tgt_rv
  rv_rv := rv_rv
  ne := ne_dart
  src_nx := src_nx
  fc_ph := fc_ok
  ph3 := ph3
  same := same
  fv_ok := fun v => ⟨dw v, src_dw v, rfl⟩
  conn := conn'
  dconn := dconn'
  euler := by simp

theorem filt (f : Fin 2688) : univ.filter (fun d => fc d = f) = {bf f, ph (bf f), ph (ph (bf f))} := by
  ext d; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro rfl; exact face3 d
  · rintro (rfl | rfl | rfl)
    · exact fc_bf f
    · exact (fc_bf_ph f).1
    · exact (fc_bf_ph f).2

theorem sum3 {M : Type*} [AddCommMonoid M] (g : Dt → M) (f : Fin 2688) :
    ∑ d ∈ univ.filter (fun d => fc d = f), g d = g (bf f) + (g (ph (bf f)) + g (ph (ph (bf f)))) := by
  obtain ⟨a, b, c, _⟩ := X_face f
  rw [filt, sum_insert (by simp [a, b]), sum_insert (by simp [c]), sum_singleton]

theorem cardf (f : Fin 2688) : (univ.filter (fun v => fc (dw v) = f)).card = ∑ d ∈ univ.filter (fun d => fc d = f), ind d := by
  unfold ind
  rw [← card_filter, filter_filter]
  apply card_bij (fun v _ => dw v)
  · intro v hv; simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact ⟨hv, by rw [src_dw]⟩
  · intro a _ b _ h; rw [← src_dw a, h, src_dw]
  · intro d hd; simp only [mem_filter, mem_univ, true_and] at hd
    exact ⟨src d, by simp [hd.2, hd.1], hd.2⟩

theorem X_all (v k : ℕ) (h : k < gt dD v) : gt dX (gt dB v + k) < 1346 := by
  by_cases hv : v < 1346
  · have h1 := deg_ok ⟨v, hv⟩
    have h2 : k < get dD v := h
    exact X_lt ⟨gt dB v + k, lt_of_lt_of_le (Nat.add_lt_add_left h2 _) h1⟩
  · have : gt dD v = 0 := by
      unfold gt
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le dD_lt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    omega

theorem walkW : ∀ (l : ℕ) (g : ℕ → Dt), (∀ i, (src (g i)).val < 450) → (∀ i, src (g (i + 1)) = tgt (g i)) →
    W l (src (g 0)) (src (g l)) (∑ i ∈ range l, Xv (g i)) := by
  intro l; induction l with
  | zero => intro g _ _; simpa using W.nil _
  | succ l ih =>
    intro g hT hg
    have h := ih (fun i => g (i + 1)) (fun i => hT (i + 1)) (fun i => hg (i + 1))
    simp only [zero_add] at h
    rw [hg 0] at h
    rw [sum_range_succ']
    obtain ⟨a, b⟩ := pos_ok (g 0) ⟨hT 0, by rw [← hg 0]; exact hT 1⟩
    have e : gt dB (src (g 0)) + ((g 0 : ℕ) - gt dB (src (g 0))) = g 0 := Nat.add_sub_cancel' a
    have e2 : gt dT (g 0) = (tgt (g 0) : ℕ) := by
      show get dT (g 0) = (Fin.ofNat 1346 (get dT (g 0)) : ℕ)
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (data_lt (g 0)).2]
    have := W.cons (v := src (g 0)) (r := src (g (l + 1))) ((g 0 : ℕ) - gt dB (src (g 0)))
      (by have b' : (g 0 : ℕ) < gt dB (src (g 0)) + gt dD (src (g 0)) := b
          have a' : gt dB (src (g 0)) ≤ g 0 := a
          omega) (by rw [e, e2]; exact h)
    rw [e] at this; exact this
end TwoGeodesics
