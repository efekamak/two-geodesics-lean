import TwoGeodesics.Data
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
/-!
# The table of closed walks

In `C`, bit `2*1346*j + x` of `C r0 l v` is set when some walk of `l` darts from `v` to `r0 + j` has flux `x`.
`chk r0` checks all closed walks of length at most 30 from the vertices `r0, ..., r0 + 14`. The thirty files in `Table/`
run it for all 450 old vertices.
-/
namespace TwoGeodesics

def gt (A i : ℕ) : ℕ := (A >>> (14 * i)) % 16384
def force (n : ℕ) (k : ℕ → ℕ) : ℕ := Nat.rec (k 0) (fun m _ => k (m + 1)) n
theorem force_eq (n : ℕ) (k : ℕ → ℕ) : force n k = k n := by cases n <;> rfl
def ors (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => ors f k ||| f k
theorem ors_bit (f : ℕ → ℕ) (x : ℕ) : ∀ n i, i < n → (f i).testBit x = true → (ors f n).testBit x = true := by
  intro n; induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i h hb
    rw [ors, Nat.testBit_or, Bool.or_eq_true]
    by_cases e : i = n
    · right; rw [← e]; exact hb
    · left; exact ih i (by omega) hb
def Mk : ℕ := ors (fun j => (2 ^ 1346 - 1) <<< (2692 * j)) 15
def red (X : ℕ) : ℕ := (X ||| (X >>> 1346)) &&& Mk
def C (r0 l : ℕ) : ℕ → ℕ := Nat.rec
  (fun v => if r0 ≤ v ∧ v < r0 + 15 then 1 <<< (2692 * (v - r0)) else 0)
  (fun _ ih v => red (ors (fun k => force (gt dT (gt dB v + k)) (fun u => ih u <<< gt dX (gt dB v + k))) (gt dD v))) l
theorem C_succ (r0 l v : ℕ) : C r0 (l + 1) v =
    red (ors (fun k => C r0 l (gt dT (gt dB v + k)) <<< gt dX (gt dB v + k)) (gt dD v)) := by
  show red (ors (fun k => force (gt dT (gt dB v + k)) (fun u => C r0 l u <<< gt dX (gt dB v + k))) (gt dD v)) = _
  simp only [force_eq]
def win (l : ℕ) : ℕ := (2 ^ (1345 - 2 * gt dY (l - 1)) - 1) <<< (gt dY (l - 1) + 1)
def andAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => andAll f k && f k
theorem andAll_ok (f : ℕ → Bool) : ∀ n, andAll f n = true → ∀ i < n, f i = true := by
  intro n; induction n with
  | zero => intro _ i h; omega
  | succ n ih =>
    intro h i hi
    rw [andAll, Bool.and_eq_true] at h
    by_cases e : i = n
    · rw [e]; exact h.2
    · exact ih h.1 i (by omega)
def chk (r0 : ℕ) : Bool := andAll (fun l => andAll (fun j =>
  Nat.beq ((C r0 (l + 1) (r0 + j) >>> (2692 * j)) &&& win (l + 1)) 0) 15) 30

theorem Mk_bit (j y : ℕ) (hj : j < 15) (hy : y < 1346) : Mk.testBit (2692 * j + y) = true := by
  apply ors_bit _ _ _ j hj
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]; simp; omega

theorem red_bit (X j x a : ℕ) (hj : j < 15) (hx : x < 1346) (ha : a < 1346) (h : X.testBit (2692 * j + x + a) = true) :
    (red X).testBit (2692 * j + (x + a) % 1346) = true := by
  have hy : (x + a) % 1346 < 1346 := Nat.mod_lt _ (by norm_num)
  rw [red, Nat.testBit_and, Mk_bit j _ hj hy, Bool.and_true, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight]
  by_cases h1 : x + a < 1346
  · left; rw [Nat.mod_eq_of_lt h1, ← add_assoc]; exact h
  · right; rw [show 1346 + (2692 * j + (x + a) % 1346) = 2692 * j + x + a by omega]; exact h

/-- Walks of `l` darts from `v` to `r` with total flux `x`. -/
inductive W : ℕ → ℕ → ℕ → ℕ → Prop
  | nil (r) : W 0 r r 0
  | cons {l r x v} (k : ℕ) : k < gt dD v → W l (gt dT (gt dB v + k)) r x → W (l + 1) v r (x + gt dX (gt dB v + k))

theorem C_sound (r0 : ℕ) (hX : ∀ v k, k < gt dD v → gt dX (gt dB v + k) < 1346) {l v r x : ℕ} (h : W l v r x)
    (h1 : r0 ≤ r) (h2 : r < r0 + 15) : (C r0 l v).testBit (2692 * (r - r0) + x % 1346) = true := by
  induction h with
  | nil r =>
    show Nat.testBit (if r0 ≤ r ∧ r < r0 + 15 then 1 <<< (2692 * (r - r0)) else 0) _ = true
    rw [if_pos ⟨h1, h2⟩, Nat.testBit_shiftLeft]; simp
  | @cons l r x v k hk _ ih =>
    rw [C_succ, Nat.add_mod, Nat.mod_eq_of_lt (hX v k hk)]
    apply red_bit _ _ _ _ (by omega) (Nat.mod_lt _ (by norm_num)) (hX v k hk)
    apply ors_bit _ _ _ k hk
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
    refine ⟨by simp, ?_⟩
    rw [Nat.add_sub_cancel]; exact ih h1 h2

theorem table (r0 : ℕ) (hc : chk r0 = true) (hX : ∀ v k, k < gt dD v → gt dX (gt dB v + k) < 1346) {l r x : ℕ}
    (hl : 1 ≤ l) (hl' : l ≤ 30) (h : W l r r x) (h1 : r0 ≤ r) (h2 : r < r0 + 15) :
    x % 1346 ≤ gt dY (l - 1) ∨ 1346 ≤ x % 1346 + gt dY (l - 1) := by
  have a := andAll_ok _ _ hc (l - 1) (by omega)
  have b := andAll_ok _ _ a (r - r0) (by omega)
  rw [Nat.sub_add_cancel hl, Nat.add_sub_cancel' h1] at b
  have c := Nat.eq_of_beq_eq_true b
  have d := C_sound r0 hX h h1 h2
  have hy : x % 1346 < 1346 := Nat.mod_lt _ (by norm_num)
  by_contra hn; push Not at hn
  have e : ((C r0 l r >>> (2692 * (r - r0))) &&& win l).testBit (x % 1346) = true := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, d, Bool.true_and, win, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    omega
  rw [c] at e; simp at e
end TwoGeodesics
