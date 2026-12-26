module

public import Moat.AegisMixed
public import Moat.TwillJump

/-! # Local moments of a shifted sampler uniformly in its second center
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aegis

open Moat.Spectral Moat.Mirror Moat.Guard
variable {L : ℕ} [NeZero L] {X I : Type} [Fintype X] [Fintype I]
    {S : Finset (Site L)} {a b r : ℝ}

open Moat.LocalTest Moat.Receiver
variable {H Q : Site L → X → ℂ} {d t u : ℝ}

variable {J K : Type} [Fintype J] [Fintype K] {F : Site L → J → X → ℂ}
    {G : Site L → K → X → ℂ} {T : Site L → Module.End ℂ (Wave X)}

open Moat.Pane Moat.Cloud
variable {Z : Finset (Site L)}

theorem travel (hd : 0 < d) (hz : Frame r Z) (hl : 128/(r*L) ≤ d)
    (x y : Site L) (H : Site L → X → ℂ) (v : Wave X) :
    (‖brick Z x y‖^4)^2*localMass (crop d x H) v ≤ 16*localMass (crop d y H) v := by
  rw [mass_crop,mass_crop,mul_sum,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [←mul_assoc,←mul_assoc]
  have he : (‖brick Z x y‖^4)^2 ≤ ‖brick Z x y‖^4 :=
    by rw [sq]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (brick_le hz.pos x y))
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right he (Twill.mask_pos ..)).trans (Twill.shift hd hl hz x y z))
    (sq_nonneg _)

theorem drift (hQ : Cradle.Canon Q b)
    (hF : ∀ y, Apart Q (F y)) (hG : ∀ y, Apart Q (G y))
    (hf : ∀ y, Apart H (F y)) (hg : ∀ y, Apart H (G y)) (hq : Apart H Q)
    (ht : ∀ y k v, lower (H k) (T y v) = T y (lower (H k) v))
    (hT : ∀ y k v, lower (Q k) (T y v) = T y (lower (Q k) v))
    (h : ∀ y v, ‖T y v‖^2 ≤ ‖v‖^2) (ha : 0 < a) (hd : 0 < d) (hz : Frame r Z)
    (hl : 128/(r*L) ≤ d)
    (v : Wave X) (hv : ∀ k, lower (H k) v = lower (Q k) v) (x y : Site L) :
    let V := sampler d F G Q ha T
    (‖brick Z x y‖^4)^2*(∑ i, localMass (crop d x H) (V y i v)) ≤
        1/a*localMass (crop d x H) v ∧
    (‖brick Z x y‖^4)^2*(∑ i, twice (crop d x H) (V y i v)) ≤
        16*((2+2*b^2)/a*localMass (crop d x H) v) := by
  intro V
  have hj : Apart (crop d x H) (crop d y Q) := by
    intro z w
    rw [crop,crop,overlap_scale,right_scale,hq z w,mul_zero,mul_zero]
  have hc (z : Site L) (w : Wave X) :
      lower (crop d x H z) (T y w) = T y (lower (crop d x H z) w) := by
    rw [lower_crop,ht,lower_crop,map_smul]
  constructor
  · refine le_trans (mul_le_of_le_one_left ?_ ?_) (first (apart_crop (hf y) d x)
      (apart_crop (hg y) d x) hj hc (h y) ha v)
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) (brick_le hz.pos x y))
  have hp := mixed (orth_crop hQ hd y)
    (apart_crop (hF y) d y) (apart_crop (hG y) d y)
    (apart_crop (hf y) d y) (apart_crop (hg y) d y) (crop_apart hq d y)
    (apart_crop (hf y) d x) (apart_crop (hg y) d x) hj hc
    (through_crop ht d y) (through_crop hT d y) (h y) ha v
    (fun z => by rw [lower_crop,lower_crop,hv])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 16))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [twice,mul_sum,mul_sum]
  exact sum_le_sum fun z _ => travel hd hz hl x y H (lower (crop d x H z) (V y i v))

end Aegis
end Moat
