import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Data.Set.Card
import TwoGeodesics.Statement
import TwoGeodesics.Data

/-!
# The graph with 1346 vertices

It is read off the packed numbers in `Data.lean`. This file proves that it is connected and planar, and that any two of
its 450 old vertices are at distance at most 14. Vertices `450, ..., 1345` are the ones added inside the triangles.
-/

namespace TwoGeodesics
open SimpleGraph

def get (A i : ℕ) : ℕ := (A >>> (14 * i)) % 16384
abbrev Dt := Fin 8064
abbrev Vx := Fin 1346
def fn (n : ℕ) [NeZero n] (A i : ℕ) : Fin n := Fin.ofNat n (get A i)
def src (d : Dt) : Vx := fn 1346 dS d
def tgt (d : Dt) : Vx := fn 1346 dT d
def rv (d : Dt) : Dt := fn 8064 dR d
def nx (d : Dt) : Dt := fn 8064 dN d
def px (d : Dt) : Dt := fn 8064 dP d
def bs (v : Vx) : Dt := fn 8064 dB v
def rk (d : Dt) : ℕ := get dK d
def fc (d : Dt) : Fin 2688 := fn 2688 dF d
def bf (i : Fin 2688) : Dt := fn 8064 dG i
def fr (d : Dt) : ℕ := get dH d

/-- Check a predicate on `0 .. 2^k-1` with recursion depth `k`. -/
def allB (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, o => p o
  | k + 1, o => allB p k o && allB p k (o + 2 ^ k)
theorem allB_sound (p : ℕ → Bool) : ∀ k o, allB p k o = true → ∀ i < 2 ^ k, p (o + i) = true
  | 0, o, h, i, hi => by
      have : i = 0 := by simpa using hi
      subst this; exact h
  | k + 1, o, h, i, hi => by
      rw [allB, Bool.and_eq_true] at h
      by_cases hk : i < 2 ^ k
      · exact allB_sound p k o h.1 i hk
      · have := allB_sound p k (o + 2 ^ k) h.2 (i - 2 ^ k) (by rw [pow_succ] at hi; omega)
        rwa [show o + 2 ^ k + (i - 2 ^ k) = o + i by omega] at this
theorem finAll {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (k : ℕ) (hk : n ≤ 2 ^ k)
    (h : allB (fun i => if h : i < n then decide (P ⟨i, h⟩) else true) k 0 = true) : ∀ d, P d := by
  intro d
  have := allB_sound _ k 0 h d.1 (d.2.trans_le hk)
  simpa [d.2] using this

theorem src_rv : ∀ d, src (rv d) = tgt d := finAll _ 13 (by norm_num) (by decide +kernel)
theorem tgt_rv : ∀ d, tgt (rv d) = src d := finAll _ 13 (by norm_num) (by decide +kernel)
theorem ne_dart : ∀ d, src d ≠ tgt d := finAll _ 13 (by norm_num) (by decide +kernel)
theorem nx_px : ∀ d, nx (px d) = d := finAll _ 13 (by norm_num) (by decide +kernel)
theorem px_nx : ∀ d, px (nx d) = d := finAll _ 13 (by norm_num) (by decide +kernel)
theorem src_nx : ∀ d, src (nx d) = src d := finAll _ 13 (by norm_num) (by decide +kernel)
theorem rk_ok : ∀ d, d = bs (src d) ∨ rk (px d) < rk d := finAll _ 13 (by norm_num) (by decide +kernel)
theorem rv_rv : ∀ d, rv (rv d) = d := finAll _ 13 (by norm_num) (by decide +kernel)
theorem fc_ok : ∀ d, fc (nx (rv d)) = fc d := finAll _ 13 (by norm_num) (by decide +kernel)
theorem fr_ok : ∀ d, d = bf (fc d) ∨ fr (rv (px d)) < fr d := finAll _ 13 (by norm_num) (by decide +kernel)
theorem fc_bf : ∀ i, fc (bf i) = i := finAll _ 13 (by norm_num) (by decide +kernel)
theorem code_lt : ∀ i : Fin 8063, (src i.castSucc).val * 1346 + (tgt i.castSucc).val < (src i.succ).val * 1346 + (tgt i.succ).val :=
  finAll _ 13 (by norm_num) (by decide +kernel)

theorem code_mono : StrictMono (fun d : Dt => (src d).val * 1346 + (tgt d).val) :=
  Fin.strictMono_iff_lt_succ.2 code_lt

/-- The explicit triangulation on 1346 vertices. -/
def T : SimpleGraph Vx where
  Adj u v := ∃ d, src d = u ∧ tgt d = v
  symm := ⟨by rintro u v ⟨d, rfl, rfl⟩; exact ⟨rv d, src_rv d, tgt_rv d⟩⟩
  loopless := ⟨by rintro u ⟨d, h1, h2⟩; exact ne_dart d (h1.trans h2.symm)⟩

def toDart (d : Dt) : T.Dart := ⟨(src d, tgt d), ⟨d, rfl, rfl⟩⟩

theorem toDart_bij : Function.Bijective toDart := by
  constructor
  · intro d e h
    have h1 : src d = src e := congrArg (fun x : T.Dart => x.fst) h
    have h2 : tgt d = tgt e := congrArg (fun x : T.Dart => x.snd) h
    exact code_mono.injective (by simp [h1, h2])
  · rintro ⟨⟨u, v⟩, h⟩
    obtain ⟨d, h1, h2⟩ := h
    exact ⟨d, SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)⟩

noncomputable def E : Dt ≃ T.Dart := Equiv.ofBijective toDart toDart_bij
def nxP : Equiv.Perm Dt := ⟨nx, px, px_nx, nx_px⟩
def rvP : Equiv.Perm Dt := ⟨rv, rv, rv_rv, rv_rv⟩
noncomputable def rot : Equiv.Perm T.Dart := (E.symm.trans nxP).trans E

theorem E_fst (d : Dt) : (E d).fst = src d := rfl

theorem orbit {α β : Type*} (f : Equiv.Perm α) (c : α → β) (b : β → α) (r : α → ℕ)
    (h1 : ∀ a, c (f a) = c a) (h2 : ∀ a, a = b (c a) ∨ r (f.symm a) < r a) (a a' : α) :
    f.SameCycle a a' ↔ c a = c a' := by
  have hz : ∀ (n : ℕ) a, c ((f ^ n) a) = c a := by
    intro n; induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; rw [pow_succ, Equiv.Perm.mul_apply, ih, h1]
  have key : ∀ (n : ℕ) a, r a = n → f.SameCycle (b (c a)) a := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha
      rcases h2 a with h | h
      · rw [← h]
      · have h3 := ih _ (ha ▸ h) (f.symm a) rfl
        have h4 : c (f.symm a) = c a := by
          have := h1 (f.symm a); rw [Equiv.apply_symm_apply] at this; exact this.symm
        rw [h4] at h3
        have h5 : f.SameCycle (b (c a)) (f (f.symm a)) := Equiv.Perm.sameCycle_apply_right.2 h3
        rwa [Equiv.apply_symm_apply] at h5
  constructor
  · rintro ⟨i, rfl⟩
    rcases i with n | n
    · simpa using (hz n a).symm
    · have := hz (n + 1) ((f ^ (Int.negSucc n)) a)
      rw [← this, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
      simp [Int.negSucc_eq]
  · intro h
    exact ((key _ a rfl).symm).trans (h ▸ key _ a' rfl)

theorem isRotation : IsRotation T rot := by
  intro d e
  have := orbit rot (fun d => d.fst) (fun v => E (bs v)) (fun d => rk (E.symm d))
    (by intro a; obtain ⟨d, rfl⟩ := E.surjective a
        simp only [rot, Equiv.trans_apply, Equiv.symm_apply_apply, E_fst]; exact src_nx d)
    (by intro a; obtain ⟨d, rfl⟩ := E.surjective a
        rcases rk_ok d with h | h
        · left; rw [E_fst, ← h]
        · right; have h' : rot.symm (E d) = E (px d) := by
            simp only [rot, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]; rfl
          rw [h']; simpa using h) d e
  exact this

theorem flip_E (d : Dt) : flip T (E d) = E (rv d) := by
  apply SimpleGraph.Dart.ext
  exact Prod.ext (src_rv d).symm (tgt_rv d).symm

theorem flip_symm_E (d : Dt) : (flip T).symm (E d) = E (rv d) := flip_E d

theorem card_faces : faces T rot = 2688 := by
  have key := orbit (rot * flip T) (fun d => fc (E.symm d)) (fun i => E (bf i)) (fun d => fr (E.symm d))
    (by intro a; obtain ⟨d, rfl⟩ := E.surjective a
        rw [Equiv.Perm.mul_apply, flip_E]
        simp only [rot, Equiv.trans_apply, Equiv.symm_apply_apply]; exact fc_ok d)
    (by intro a; obtain ⟨d, rfl⟩ := E.surjective a
        rcases fr_ok d with h | h
        · left; simp only [Equiv.symm_apply_apply]; rw [← h]
        · right
          have : (rot * flip T).symm (E d) = E (rv (px d)) := by
            rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, flip_E, rv_rv]
            simp only [rot, Equiv.trans_apply, Equiv.symm_apply_apply]
            exact congrArg E (nx_px d).symm
          rw [this]; simpa using h)
  unfold faces
  have e : Quotient (Equiv.Perm.SameCycle.setoid (rot * flip T)) ≃ Fin 2688 :=
    Equiv.ofBijective (Quotient.lift (fun d => fc (E.symm d)) (fun a b h => (key a b).1 h)) (by
      constructor
      · intro x y; induction x using Quotient.inductionOn; induction y using Quotient.inductionOn
        intro h; exact Quotient.sound ((key _ _).2 h)
      · intro i; exact ⟨Quotient.mk _ (E (bf i)), by simp [fc_bf]⟩)
  rw [Nat.card_congr e, Nat.card_fin]

theorem card_edges : Nat.card T.edgeSet = 4032 := by
  classical
  have : DecidableRel T.Adj := Classical.decRel _
  have h := T.dart_card_eq_twice_card_edges
  have h2 : Fintype.card T.Dart = 8064 := by rw [← Fintype.card_congr E, Fintype.card_fin]
  have h3 : Nat.card T.edgeSet = T.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  omega

/-! Distances: `ball k` holds, in row `v`, the set of vertices at distance at most `k` from `v`. -/
def row (M v : ℕ) : ℕ := (M >>> (450 * v)) % 2 ^ 450
def piece (M i : ℕ) : ℕ := if i < 8064 ∧ get dS i < 450 ∧ get dT i < 450 then row M (get dT i) <<< (450 * get dS i) else 0
def stepA (M : ℕ) : ℕ → ℕ → ℕ
  | 0, o => piece M o
  | k + 1, o => stepA M k o ||| stepA M k (o + 2 ^ k)
def idM : ℕ → ℕ
  | 0 => 0
  | k + 1 => idM k ||| (1 <<< (451 * k))
def ball : ℕ → ℕ
  | 0 => idM 450
  | k + 1 => ball k ||| stepA (ball k) 13 0

theorem data_lt : ∀ d : Dt, get dS d < 1346 ∧ get dT d < 1346 := finAll _ 13 (by norm_num) (by decide +kernel)
theorem ball_full : ball 14 = 2 ^ (450 * 450) - 1 := by decide +kernel

def Snd (M k : ℕ) : Prop := ∀ v u : Vx, v.val < 450 → u.val < 450 → M.testBit (450 * v + u) = true → ∃ p : T.Walk v u, p.length ≤ k

theorem Snd.step {M k : ℕ} (h : Snd M k) : ∀ j o, Snd (stepA M j o) (k + 1) := by
  intro j; induction j with
  | zero =>
    intro o v u hv hu hb
    rw [stepA, piece] at hb
    split at hb
    case isFalse => simp at hb
    case isTrue hj =>
      obtain ⟨hj, d1, d2⟩ := hj
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, row, Nat.testBit_mod_two_pow,
        Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight] at hb
      obtain ⟨h1, h2, h3⟩ := hb
      have e1 : get dS o = v.val := by omega
      have e2 : 450 * v.val + u.val - 450 * get dS o = u.val := by omega
      rw [e2] at h3
      have d2' : get dT o < 1346 := by omega
      obtain ⟨p, hp⟩ := h ⟨get dT o, d2'⟩ u d2 hu h3
      have adj : T.Adj v ⟨get dT o, d2'⟩ := ⟨⟨o, hj⟩,
        Fin.ext (by simp [src, fn, e1]), Fin.ext (by simp [tgt, fn, Nat.mod_eq_of_lt d2'])⟩
      exact ⟨Walk.cons adj p, by simpa using hp⟩
  | succ j ih =>
    intro o v u hv hu hb
    rw [stepA, Nat.testBit_or, Bool.or_eq_true] at hb
    exact hb.elim (ih _ v u hv hu) (ih _ v u hv hu)

theorem snd_id : ∀ j ≤ 450, Snd (idM j) 0 := by
  intro j; induction j with
  | zero => intro _ v u _ _ hb; simp [idM] at hb
  | succ j ih =>
    intro hj v u hv hu hb
    rw [idM, Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact ih (by omega) v u hv hu hb
    · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hb
      have : v = u := Fin.ext (by omega)
      subst this; exact ⟨Walk.nil, by simp⟩

theorem snd_ball : ∀ k, Snd (ball k) k
  | 0 => snd_id 450 le_rfl
  | k + 1 => by
    intro v u hv hu hb
    rw [ball, Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · obtain ⟨p, hp⟩ := snd_ball k v u hv hu hb; exact ⟨p, by omega⟩
    · exact (snd_ball k).step 13 0 v u hv hu hb

/-- Extra length for the added vertices. -/
def ex (v : Vx) : ℕ := if v.val < 450 then 0 else 1

theorem nb_old : ∀ d : Dt, (src d).val < 450 ∨ (tgt d).val < 450 := finAll _ 13 (by norm_num) (by decide +kernel)
theorem src_bs : ∀ v : Vx, src (bs v) = v := finAll _ 13 (by norm_num) (by decide +kernel)

theorem near (v : Vx) : ∃ x : Vx, x.val < 450 ∧ ∃ p : T.Walk v x, p.length ≤ ex v := by
  by_cases h : v.val < 450
  · exact ⟨v, h, Walk.nil, by simp⟩
  · have h1 := src_bs v
    have ad : T.Adj v (tgt (bs v)) := ⟨bs v, h1, rfl⟩
    refine ⟨tgt (bs v), (nb_old (bs v)).resolve_left (by rw [h1]; exact h), Walk.cons ad Walk.nil, ?_⟩
    have h2 : ex v = 1 := by simp [ex, h]
    rw [h2, Walk.length_cons, Walk.length_nil]

theorem short_walk (v u : Vx) : ∃ p : T.Walk v u, p.length ≤ 14 + ex v + ex u := by
  obtain ⟨x, hx, p, hp⟩ := near v
  obtain ⟨y, hy, q, hq⟩ := near u
  obtain ⟨r, hr⟩ := snd_ball 14 x y hx hy (by
    rw [ball_full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; omega)
  exact ⟨(p.append r).append q.reverse, by simp; omega⟩

theorem dist_le (v u : Vx) : T.dist v u ≤ 14 + ex v + ex u := by
  obtain ⟨p, hp⟩ := short_walk v u; exact (SimpleGraph.dist_le p).trans hp

theorem planar : IsConnectedPlanar T := by
  refine ⟨?_, ?_, rot, isRotation, ?_⟩
  · have : Nonempty Vx := ⟨0⟩
    exact ⟨fun v u => ⟨(short_walk v u).choose⟩⟩
  · intro h
    have : T.Adj (src 0) (tgt 0) := ⟨0, rfl, rfl⟩
    rw [h] at this; exact this
  · rw [card_faces, card_edges, Nat.card_fin]

end TwoGeodesics
