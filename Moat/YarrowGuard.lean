module

public import Moat.AspenResolve

/-! # Guard both the observed site and the local high modes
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

def bank (G : I → X → ℂ) (f : X → ℂ) (t : ℝ) := scaled t (modes f G)
def barrier (G : I → X → ℂ) (f : X → ℂ) (t : ℝ) : Module.End ℂ (Wave X) :=
  resolve (bank G f t) one_pos ∘ₗ resolve (bank G f t) one_pos


theorem close (G : I → X → ℂ) (f : X → ℂ) (t : ℝ) (v : 𝑿) :
    ‖(barrier G f t) v-v‖^2 ≤ 4*t^2*(‖lower f v‖^2 + localMass G v) := by
  change ‖Aspen.shield (bank G f t) v-v‖^2 ≤ _
  simpa only [bank,single_scale,modes_mass,mul_assoc] using Aspen.close (bank G f t) v

theorem reduce (G : I → X → ℂ) (f : X → ℂ) (t : ℝ) (v : 𝑿) :
    ‖(barrier G f t) v‖^2 ≤ ‖v‖^2 := (Myrtle.contract (bank G f t) _).trans (Myrtle.contract _ _)

theorem control (ht : 1 ≤ t) (G : I → X → ℂ) (f : X → ℂ) (v : 𝑿) :
    localMass (modes f G) ((barrier G f t) v) + twice (modes f G) ((barrier G f t) v) + Verbena.thrice (modes f G) ((barrier G f t) v) ≤
      (2/t^2)*‖v‖^2 := by
  have ht₀ := zero_lt_one.trans_le ht
  have h := Aspen.control (a:=t) (B:=(modes f G)) (G:=bank G f t) (fun _ => le_rfl) v
  change t^2*localMass (modes f G) ((barrier G f t) v)+t^4*twice (modes f G) ((barrier G f t) v)+t^6*Verbena.thrice (modes f G) ((barrier G f t) v) ≤ _ at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 2 ≤ 4))
    (twice_nonneg (modes f G) ((barrier G f t) v))
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 2 ≤ 6))
    (show 0 ≤ Verbena.thrice (modes f G) ((barrier G f t) v) from sum_nonneg fun _ _ => twice_nonneg ..)
  linarith only [h,h₁,h₂]

theorem extract (G : I → X → ℂ) (f : X → ℂ) (v : 𝑿) {B : ℝ}
    (h : localMass (modes f G) v + twice (modes f G) v + Verbena.thrice (modes f G) v ≤ B) :
    localMass G v + twice G v ≤ B ∧
    ‖lower f v‖^2 + localMass G (lower f v) + twice G (lower f v) ≤ B := by
  have h₀ : Included G (modes f G) := fun u => by rw [modes_mass]; exact le_add_of_nonneg_left (sq_nonneg _)
  have h₁ := h₀.twice_le v
  have h₂ : localMass G (lower f v) ≤ twice (modes f G) v := by
    refine (h₀ (lower f v)).trans ?_
    change _ ≤ ∑ i, localMass (modes f G) (lower (modes f G i) v)
    rw [Fintype.sum_option]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => mass_nonneg ..)
  have h₃ : twice G (lower f v) ≤ Verbena.thrice (modes f G) v := by
    refine (h₀.twice_le (lower f v)).trans ?_
    rw [Verbena.thrice,Fintype.sum_option]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => twice_nonneg ..)
  rw [modes_mass] at h
  constructor
  · linarith only [h,h₁,h₃,sq_nonneg ‖lower f v‖,twice_nonneg G (lower f v)]
  linarith only [h,h₂,h₃,mass_nonneg G v]

theorem moments (ht : 1 ≤ t) (G : I → X → ℂ) (f : X → ℂ) (v : 𝑿) :
    localMass G ((barrier G f t) v)+twice G ((barrier G f t) v) ≤ (2/t^2)*‖v‖^2 ∧
    ‖lower f ((barrier G f t) v)‖^2 + localMass G (lower f ((barrier G f t) v)) + twice G (lower f ((barrier G f t) v)) ≤
      (2/t^2)*‖v‖^2 :=
  extract G f _ (control ht G f v)

end Yarrow
end Moat
