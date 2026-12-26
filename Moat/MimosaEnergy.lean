module

public import Moat.MimosaCopies

/-! # An energy comparison for changing the color of the local test
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mimosa
open Moat.LocalTest Moat.Guard Moat.Dual Moat.Valve Moat.Sorrel
variable {X I J K : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K]
    {F G : I → X → ℂ} {B : J → X → ℂ} {C : K → X → ℂ} {a b e : ℝ}
    {v w : Wave X}
set_option maxHeartbeats 800000


theorem small (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    ‖offset F ha v‖^2 ≤ ‖v‖^2 := by
  rw [offset,norm_sub_sq (𝕜:=ℂ),norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,inner_smul_right]
  change _ - 2*(((2*a:ℝ):ℂ)*⟪v,resolve F ha v⟫_ℂ).re + _ ≤ _
  rw [Complex.re_ofReal_mul,← Complex.conj_re (⟪v,resolve F ha v⟫_ℂ),inner_conj_symm]
  have hh : (⟪resolve F ha v,v⟫_ℂ).re = Valve.charge F a (resolve F ha v) := response_eq _ ha _
  rw [hh,Valve.charge]
  linarith only [mul_nonneg ha.le (mass_nonneg F (resolve F ha v))]

theorem exterior (hs : Apart F B) (ha : 0 < a) (v : Wave X) :
    Valve.charge F a (offset B ha v) ≤ Valve.charge F a v := by
  refine add_le_add (mul_le_mul_of_nonneg_left (small ..) ha.le) ?_
  refine sum_le_sum fun i _ => ?_
  rw [offset,map_sub,map_smul,resolve_comm B _ ha (hs i)]
  exact small B ha _

theorem residual (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    denominator F a (offset F ha v) = occ F v-(a:ℂ) • v := by
  rw [offset,map_sub,map_smul,solution,denom_apply]
  push_cast
  module

theorem energy (F : I → X → ℂ) (ha : 0 < a) (v w : Wave X) (e : ℝ) :
    2*e*(⟪v,denominator F a w⟫_ℂ).re ≤ e^2*Valve.charge F a v + Valve.charge F a w := by
  have h := optimum F ha (denominator F a w) ((e:ℂ) • v)
  rw [response_eq,show resolve F ha (denominator F a w) = w from
    denom_injective F ha (solution ..),inner_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul] at h
  have he : Valve.charge F a ((e:ℂ) • v) = e^2*Valve.charge F a v := by
    rw [Valve.charge,Valve.charge,←denom_re,←denom_re,map_smul,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    ring
  linarith only [h,he]

omit [Fintype X] in
theorem perturb (ha : 0 < a) (he : 0 < e) {b : ℝ} (h : ‖w‖^2 ≤ e^2*a*b)
    (v : Wave X) :
    2*e*(⟪v,w⟫_ℂ).re ≤ e^2*(a*‖v‖^2+b) := by
  have hr := mul_le_mul_of_nonneg_left
    ((Complex.re_le_norm (⟪v,w⟫_ℂ)).trans (norm_inner_le_norm ..)) (mul_nonneg he.le ha.le)
  apply le_of_mul_le_mul_left _ ha
  linarith only [hr,h,sq_nonneg (e*a*‖v‖-‖w‖)]

end Mimosa
end Moat
