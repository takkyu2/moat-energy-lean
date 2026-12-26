module

public import Moat.ValveDefect
public import Moat.ValveLocal

/-! # The averaged defect and sharp charge in one finite box
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Valve
open LocalTest Guard Moat.Dual
variable {X I J H : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype H]
    {a b c t : ℝ} {f g : X → ℂ} {F : I → X → ℂ} {G : J → X → ℂ}
    {φ ψ : Wave X}

variable {P : I → I → ℝ} {D : ℝ}
namespace Mesh
variable (h : Mesh P b D)
variable {B : I → X → ℂ}
include h

theorem spread (F B : I → X → ℂ) (ha : 0 < a) (hf : ∀ i, weight (F i) ≤ a)
    (v : Wave X) :
    (∑ y, ∑ i, response (window (square P y) F) ha
      (lower (window (square P y) B i) (lower (F y) v))) ≤
      D^4*localMass B v := by
  rw [sum_comm,localMass,mul_sum]
  apply sum_le_sum
  intro i _
  refine le_trans ?_ (h.local_mean F ha hf i (lower (B i) v))
  apply le_of_eq
  apply sum_congr rfl
  intro y _
  rw [window,lower_scale,response_smul,sq_sqrt (h.squared.pos y i),
    lower_comm (B i),h.squared.sym y i]

omit h [Fintype I] in
theorem shifted {Q : I → ℝ} (hs : Apart F B) : Apart (window Q F) (window Q B) := by
  intro i j
  rw [window,overlap_scale]
  have he : overlap (window Q B j) (F i) = 0 := by
    rw [window,overlap_scale,hs.flip j i,mul_zero]
  rw [Record.orth_rev he,mul_zero]

theorem mean_defect (hs : Apart F B) (ha : 0 < a)
    (hf : ∀ i, weight (F i) ≤ c) (hc : c ≤ a) (v : Wave X) :
    4*(∑ y, defect (window (square P y) F) (window (square P y) B) ha (lower (F y) v)) ≤
      Fintype.card I * ((a+4*c)*‖v‖^2) + localMass F v + 4*D^4*localMass B v := by
  have ht := sum_le_sum (s:=univ) fun y _ => defect_le (shifted (Q:=square P y) hs) ha (lower (F y) v)
  rw [sum_add_distrib,←mul_sum] at ht
  linarith only [ht,mean_tangent h.toKernel F ha hf hc v,
    h.spread F B ha (fun i => (hf i).trans hc) v]

theorem mean_charge (hs : Apart F B) (ha : 0 < a) (v : Wave X) :
    4*a*(∑ y, budget (window (square P y) F) (window (square P y) B) ha v) ≤
      Fintype.card I*(a*‖v‖^2) + localMass F v + localMass B v := by
  have ht := sum_le_sum (s:=univ) fun y _ => joint (shifted (Q:=square P y) hs) ha v
  rw [sum_add_distrib,sum_add_distrib,mean_mass h.squared,mean_mass h.squared,
    ← mul_sum] at ht
  simpa using ht

end Mesh
end Valve
end Moat
