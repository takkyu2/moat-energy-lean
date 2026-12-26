module

public import Moat.MosaicRows
public import Moat.GraftSignal

/-! # Norm and stability of the local mixing map
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Mosaic
open Moat.Bath
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {L B K : ℕ} [NeZero L] [NeZero B]
    {u v : Wave X} {i j : I} {x y : X} {a b c t n : ℝ}

open Moat.Graft
variable {s r : Quad → I} {c d : Quad → ℝ} {z : ℂ} {ε : ℝ}


theorem four {a : ℝ} {E : Type} [SeminormedAddCommGroup E]
    {f : Quad → E} (h : ∀ i, ‖f i‖ ≤ a) :
    ‖∑ i, f i‖ ≤ 4*a := by
  refine (norm_sum_le ..).trans ((sum_le_sum fun i _ => h i).trans_eq ?_)
  simp [Quad]

omit [Fintype X] in
theorem blend_norm (hu : ‖u‖ = 1) (s : Quad → I) (h : UnitRow c) (v : Wave X) :
    ‖blend u s c v‖ ≤ 4*‖v‖ := by
  rw [blend_apply]
  refine four fun i => ?_
  rw [norm_smul,port_norm hu,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.size i)

omit [Fintype X] in
theorem Main.single (h : Main c) (s : Quad → I) (u v : Wave X) :
    blend u s c v = port u (cell s main) v := by
  simp [blend_apply,h _,ite_smul]

def Close (ε : ℝ) (s r : Quad → I) (c d : Quad → ℝ) :=
  ∀ i, |c i - d i| ≤ ε ∧ (c i = 0 ∨ d i = 0 ∨ s i = r i)

omit [Fintype I] in
theorem Close.symm (h : Close ε s r c d) : Close ε r s d c := by
  intro i
  rcases h i with ⟨h₁,h₂⟩
  rw [abs_sub_comm]
  exact ⟨h₁,by tauto⟩

omit [Fintype X] in
theorem blend_close (hu : ‖u‖ = 1) (h : Close ε s r c d) (v : Wave X) :
    ‖blend u s c v - blend u r d v‖ ≤ 4*(ε*‖v‖) := by
  rw [blend_apply,blend_apply,←sum_sub_distrib]
  refine four fun i => ?_
  obtain ⟨ha,hb⟩ := h i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  rcases hb with hb|hb|hb
  · simp [hb,norm_smul,port_norm hu]
  · simp [hb,norm_smul,port_norm hu]
  · rw [show cell s i = cell r i from Prod.ext rfl hb,←sub_smul,←Complex.ofReal_sub,
      norm_smul,Complex.norm_real,Real.norm_eq_abs,port_norm hu]

theorem density (hu : ‖u‖ = 1) (s : Quad → I) (h : UnitRow c)
    (x : X) (z : ℂ) :
    |‖(lower (mode s c x) + z • (1 : Module.End ℂ (Wave (Space I X)))) (copies (Label I) u)‖ - ‖z‖| ≤
      4*‖ann x u‖ := by
  rw [LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,mode_copies]
  have ht := abs_norm_sub_norm_le (blend u s c (ann x u) + z • copies (Label I) u)
    (z • copies (Label I) u)
  rw [add_sub_cancel_right,norm_smul,copies_unit _ hu,mul_one] at ht
  exact ht.trans (blend_norm hu _ h _)

end Mosaic
end Moat
