module

public import Moat.SideMasks
public import Moat.SharpShift
public import Moat.ExpandShift

/-! # Rectangular pair tests with separate costs for the commutator and the normal part
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Side
open Moat.Chords Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v : ℝ}


open Moat.Spectral Moat.Localized Moat.Dual
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R : Finset (Site L)}
    {a b c e r h : ℝ}


def Charged (K : Square L) (ψ : Wave (Site L)) (R : Finset (Site L)) (a : ℝ) :=
  ∀ S T, S ⊆ R → T ⊆ R → |rect K S T| ≤ a*√(occ ψ S)

variable {I J : Type} [Fintype I] [Fintype J] {M : Family L I J}

theorem Charged.increase {K : Square L} (hh : Charged K ψ R a) (hab : a ≤ b) :
    Charged K ψ R b := fun S T hs ht =>
  (hh S T hs ht).trans (mul_le_mul_of_nonneg_right hab (sqrt_nonneg _))

theorem Charged.subtract {W U : VectorMask L I J}
    (h : Charged (bundle ψ M W) ψ R a) (h' : Charged (bundle ψ M U) ψ R b) :
    Charged (bundle ψ M (W-U)) ψ R (a+b) := by
  intro S T hs ht
  rw [rect_bundle_sub,add_mul]
  exact (abs_sub ..).trans (add_le_add (h _ _ hs ht) (h' _ _ hs ht))

theorem Charged.gap {W U V : VectorMask L I J}
    (h : Charged (bundle ψ M (W-U)) ψ R a) (h' : Charged (bundle ψ M (U-V)) ψ R b) :
    Charged (bundle ψ M (W-V)) ψ R (a+b) := by
  intro S T hs ht
  have he := add_le_add (h _ _ hs ht) (h' _ _ hs ht)
  rw [rect_bundle_sub,rect_bundle_sub,←add_mul] at he
  rw [rect_bundle_sub]
  exact (abs_sub_le ..).trans he

theorem shell_count (ht : 0 ≤ t) (hL : 1 ≤ t*L) (hh : T ⊆ shell L t) :
    (T.card:ℝ) ≤ 8*t*volume L :=
  (Nat.cast_le.mpr (card_le_card hh)).trans (shell_card ht hL)

theorem from_priced {K : Square L} (ha : 0 ≤ a) (ht : 0 < t) (hL : 1 ≤ t*L)
    (hn : (N:ℝ) ≤ t*volume L) (hh : Priced K ψ N (shell L t) a) :
    Charged K ψ (shell L t) (a*(5*√t*√(volume L))) := by
  intro S T hs hh'
  refine (hh S T hs hh').trans ?_
  rw [pay,sqrt_mul (occ_nonneg ..),mul_comm (√(occ ψ S)),mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)) ha
  have hv := volume_pos L
  rw [sqrt_le_iff,mul_pow,mul_pow,sq_sqrt ht.le,sq_sqrt hv.le]
  exact ⟨by positivity, by linarith only [hn,shell_count ht.le hL hh',mul_pos ht hv]⟩

def fee (L N : ℕ) (d t a b : ℝ) :=
  10000000000000000*√t*(a*√(volume L)+b*factor d t*√N/d^2)

omit [NeZero L] in
theorem fee_add (L N : ℕ) (d t a b c e : ℝ) :
    fee L N d t a b + fee L N d t c e = fee L N d t (a+c) (b+e) := by
  unfold fee
  ring

theorem fee_mono (L N : ℕ) [NeZero L] (hd : 0 < d) (t : ℝ) (ha : a ≤ c) (hb : b ≤ e) :
    fee L N d t a b ≤ fee L N d t c e := by
  have hf := factor_pos hd t
  unfold fee
  gcongr

theorem fee_nonneg (L N : ℕ) [NeZero L] (hd : 0 < d) (t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ fee L N d t a b := by
  simpa [fee] using fee_mono L N hd t ha hb

theorem comm_cost (ht : 0 < t) (hL : 1 ≤ t*L) (hh : T ⊆ shell L t) (d r : ℝ) :
    8*T.card*(100000000000*cap d r)^2 ≤
    (10000000000000000*√t*(cap d r * √(volume L)))^2 := by
  have hv := volume_pos L
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (shell_count ht.le hL hh)
    (by norm_num : (0:ℝ) ≤ 8)) (sq_nonneg _)).trans ?_
  simp only [mul_pow,sq_sqrt ht.le,sq_sqrt hv.le]
  linarith only [mul_nonneg (mul_pos ht hv).le (sq_nonneg (cap d r))]

theorem normal_cost (hψ : State rep N ψ) (hd : 0 < d) (ht : 0 < t) (hr : 0 < r)
    (hz : Sized r Z) (T : Finset (Site L)) :
    2*((100000000000*r/d^2)^2 * (400*t*volume L*(factor d t)^2))/Z.card * occ ψ T ≤
      (10000000000000000*√t*(1*factor d t*√N/d^2))^2 := by
  have hv := volume_pos L
  have hx := hz.1
  have he := (sqrt_le_iff.mp hz.2.2).2
  have hf := factor_pos hd t
  refine (mul_le_mul_of_nonneg_left (occ_le hψ T) (by positivity)).trans ?_
  rw [show 2*((100000000000*r/d^2)^2 * (400*t*volume L*(factor d t)^2))/Z.card =
    2*((100000000000*r/d^2)^2 * (400*t*(factor d t)^2))*(volume L/Z.card) by ring]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
    (Nat.cast_nonneg _)).trans ?_
  simp only [div_pow,mul_pow,sq_sqrt ht.le,sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  norm_num
  linarith only [Nat.cast_nonneg (α:=ℝ) N]

theorem allowance_shift (hψ : State rep N ψ) (hm : Free M)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (ht : 0 < t) (hL : 1 ≤ t*L)
    (hr : 0 < r) (hrt : r ≤ t) (hz : Padded r Z)
    (W : VectorMask L I J)
    (hw : ∀ l ∈ shell L (3*t), ∀ q ∈ shell L t, (∑ i, ∑ j, |W i j l q|) ≤ allowance d t r l q) :
    Charged (bundle ψ M (smear Z W)) ψ (shell L t) (fee L N d t (cap d r) 1) := by
  intro S T hs ht'
  obtain ⟨hz,Y,hy⟩ := hz
  have hv := volume_pos L
  have hh : ∀ k ∈ S, ∀ z ∈ Z, k+z ∈ shell L (3*t) := fun k hk =>
    pushed (Z:=Z) (fun w h => ⟨(hz.2.1 w h).1.trans hrt,(hz.2.1 w h).2.trans hrt⟩) k (hs hk)
  have hu := weighted_smear (T:=T) (by positivity) hψ.unit hm hy W hh
    (fun l hl q hq => (hw l hl q (ht' hq)).trans (allowance_uniform hd hr.le t l q))
    (fun q hq => (sum_le_sum (fun l hl => pow_le_pow_left₀
      (by positivity) (hw l hl q (ht' hq)) 2)).trans (allowance_sum hd hd' ht hL hr.le q))
  have ha := cap_nonneg d hr.le
  have hc := fee_nonneg L N hd t ha zero_le_one
  have hf := factor_pos hd t
  have ho := occ_nonneg ψ S
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt ho]
  refine hu.trans (mul_le_mul_of_nonneg_right
    ((add_le_add (comm_cost ht hL ht' d r) (normal_cost hψ hd ht hr hz T)).trans ?_) ho)
  rw [fee,mul_add,add_sq]
  linarith only [show 0 ≤ 2*(10000000000000000*√t*(cap d r * √(volume L)))*
    (10000000000000000*√t*(1*factor d t*√N/d^2)) by positivity]

end Side
end Moat
