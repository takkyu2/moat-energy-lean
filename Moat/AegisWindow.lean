module

public import Moat.AegisHidden
public import Moat.AegisInput
public import Moat.TwillWeight

/-! # The local resolvent uses a weighted private copy of the high channel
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

def crop (d : ℝ) (y : Site L) (H : Site L → X → ℂ) (z : Site L) :=
  scale (√(Twill.mask d (z-y))) (H z)

theorem lower_crop (d : ℝ) (y : Site L) (H : Site L → X → ℂ) (z : Site L) (v : Wave X) :
    lower (crop d y H z) v = ((√(Twill.mask d (z-y))):ℂ) • lower (H z) v :=
  lower_scale ..

theorem mass_crop (d : ℝ) (y : Site L) (H : Site L → X → ℂ) (v : Wave X) :
    localMass (crop d y H) v =
      ∑ z, Twill.mask d (z-y)*‖lower (H z) v‖^2 := by
  simp only [localMass,lower_crop,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,sq_sqrt (Twill.mask_pos ..)]

theorem twice_crop (d : ℝ) (y : Site L) (H : Site L → X → ℂ) (v : Wave X) :
    twice (crop d y H) v =
      ∑ z, ∑ w, Twill.mask d (z-y)*Twill.mask d (w-y)*‖lower (H w) (lower (H z) v)‖^2 := by
  simp only [twice,lower_crop,map_smul,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,sq_sqrt (Twill.mask_pos ..),mul_assoc]
  <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem average (hd : 0 < d) (hl : 1 ≤ d*L) (H : Site L → X → ℂ) (v : Wave X) :
    (∑ y, localMass (crop d y H) v) ≤ (102*d*L)^2*localMass H v := by
  simp only [mass_crop]
  rw [sum_comm,localMass,mul_sum]
  exact sum_le_sum fun z _ => by
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (Twill.centered hd hl z) (sq_nonneg _)

theorem orth_crop (hQ : Cradle.Canon Q a) (hd : 0 < d) (y : Site L) :
    Orth (crop d y Q) a := by
  constructor
  · intro z w he
    rw [crop,crop,overlap_scale,right_scale,hQ,if_neg he,mul_zero,mul_zero]
  intro z
  have he : weight (Q z) = a := by
    have hh := hQ z z
    rw [overlap_self,if_pos rfl] at hh
    exact Complex.ofReal_injective hh
  rw [crop,weight_scale,sq_sqrt (Twill.mask_pos ..)]
  exact (mul_le_of_le_one_left (weight_nonneg _) (Twill.mask_le hd _)).trans_eq he

variable {J : Type} [Fintype J] {G : J → X → ℂ}
theorem apart_crop (h : Apart H G) (d : ℝ) (y : Site L) :
    Apart (crop d y H) G := by
  intro z j
  rw [crop,overlap_scale,h z j,mul_zero]

theorem crop_apart (h : Apart H Q) (d : ℝ) (y : Site L) :
    Apart (crop d y H) (crop d y Q) := by
  intro z w
  rw [crop,crop,overlap_scale,right_scale,h z w,mul_zero,mul_zero]

end Aegis
end Moat
