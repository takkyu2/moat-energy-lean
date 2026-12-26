module

public import Moat.SlantLadder

/-! # First order drift still fits the commutator price
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Slant

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {m n : ℕ} {z : Site L}
open Moat.Crest
variable {M : Family L (CenterIndex d) (CenterIndex d)}

theorem drift_scalar (ht : 0 < t) (ha : 0 < a) (hp : 0 < p) (hp' : p ≤ 1)
    (hd : 0 < d) (hdp : d ≤ p^2) (hpa : p*a ≤ t) :
    √(t+a)*Prism.motion d (t+a) ≤ 4*t*√t/d^2 := by
  have hr : p*(t+a) ≤ 2*t := by
    linarith only [hpa,mul_le_mul_of_nonneg_right hp' ht.le]
  have hs : p*√(t+a) ≤ 2*√t := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt ht.le]
    linarith only [hr,ht,mul_le_mul_of_nonneg_right
      (pow_le_of_le_one hp.le hp' (by decide : 2 ≠ 0)) (show 0 ≤ t+a by positivity)]
  refine (mul_le_mul_of_nonneg_left (min_le_right ..) (sqrt_nonneg _)).trans ?_
  have he := mul_le_mul hr hs (by positivity) (by positivity)
  have hh := mul_le_mul_of_nonneg_right hdp (show 0 ≤ (t+a)*√(t+a) by positivity)
  field_simp
  linarith only [he,hh]

theorem drift (f : Setup d t p a u S T)
    (hψ : State rep N ψ) (hM : Free M) (hσ : σ^2 = 1)
    (hm : FitsWidth L t m) (hn : FitsWidth L a n) (hpa : p*a ≤ t)
    (hp' : p ≤ 1) (hdp : d ≤ p^2) (hN : (N:ℝ) ≤ t*𝑉) :
    |rect (bundle ψ M (formMask L σ d - smear (box L u m n) (formMask L σ d))) S T| ≤
      bill ψ T d a t * √(occ ψ S) := by
  have ht := f.ht
  have ha := hn.pos
  have he : t ≤ t+a := by linarith
  have hv := volume_pos L
  have hh := Prism.drift_charge hψ hM f.hd f.hd' hσ (show 0 < t+a by positivity)
    (f.hL.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)))
    (hN.trans (mul_le_mul_of_nonneg_right he hv.le))
    (buffer f.hu hm.le hn.le hm.count hn.count).1
    (fun z hz k => (gap_le hm hn f.hu f.hu' hz k).trans (by linarith))
  have hs := shell_mono L he
  refine (hh S T (f.hs.trans hs) (f.ht'.trans hs)).trans
    (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
  rw [Side.fee,zero_mul,zero_mul,zero_div,add_zero,bill,mul_add]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  have h₁ := mul_le_mul_of_nonneg_right (drift_scalar ht ha f.hp hp' f.hd hdp hpa)
    (sqrt_nonneg 𝑉)
  rw [mul_div_assoc] at h₁
  linarith only [h₁,show 0 ≤ t*(√t/d^2) * √𝑉 by positivity]

end Slant
end Moat
