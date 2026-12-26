module

public import Moat.CradleBound
public import Moat.MyrtleInput

/-! # Control two creations by three weighted moments
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Yarrow
open Moat.LocalTest Moat.Guard Moat.Cradle Moat.Myrtle
variable {X I : Type} [Fintype X] [Fintype I] {t r : ℝ}
    {H G : I → X → ℂ} {f : X → ℂ} {w : I → ℝ}
    {V : I → I → Wave X}
local notation "𝑿" => Wave X
local notation "𝑽" => I → I → 𝑿
set_option maxHeartbeats 900000

def rowset (w : I → ℝ) (H : I → X → ℂ) (i : I) := scale (√((w i)⁻¹)) (H i)

def line (w : I → ℝ) (b : Wave X → ℝ) (V : 𝑽) :=
  ∑ i, ∑ j, w i*w j*b (V i j)

def strength (G : I → X → ℂ) (u : 𝑿) := ‖u‖^2 + localMass G u + twice G u

def bill (w : I → ℝ) (G : I → X → ℂ) (V : 𝑽) := line w (strength G) V

omit [Fintype X] in
theorem mass_le (hw : ∀ i, 1 ≤ w i) (V : 𝑽) : Cradle.mass V ≤ front w V :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le (hw i) (hw j))

theorem drift_eq (hw : ∀ i, 1 ≤ w i) (H : I → X → ℂ) (P : I → 𝑿) :
    net w (drift H P) = ∑ i, w i * localMass (rowset w H) (P i) := by
  have hp i := zero_le_one.trans (hw i)
  simp only [net,drift,localMass,rowset,lower_scale,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt (inv_nonneg.mpr (hp _)),mul_sum,div_eq_mul_inv,
    mul_assoc]

theorem mid_eq (hw : ∀ i, 1 ≤ w i) (H : I → X → ℂ) (V : 𝑽) :
    mid H w V = line w (localMass (rowset w H)) V := by
  have hp i := zero_le_one.trans (hw i)
  simp only [mid,row,line,localMass,rowset,lower_scale,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt (inv_nonneg.mpr (hp _)),mul_sum,div_eq_mul_inv]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem back_eq (hw : ∀ i, 1 ≤ w i) (H : I → X → ℂ) (V : 𝑽) :
    back H w V = line w (twice (rowset w H)) V := by
  have hp i := zero_le_one.trans (hw i)
  simp only [back,net,drift,row,line,twice,rowset,lower_scale,map_smul,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt (inv_nonneg.mpr (hp _)),mul_sum,div_eq_mul_inv]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem bill_eq (hw : ∀ i, 1 ≤ w i) (H : I → X → ℂ) (V : 𝑽) :
    bill w (rowset w H) V = front w V + mid H w V + back H w V := by
  rw [mid_eq hw,back_eq hw]
  simp only [bill,line,strength,front,mul_add,sum_add_distrib]

end Yarrow
end Moat
