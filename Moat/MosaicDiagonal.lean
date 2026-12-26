module

public import Moat.MosaicWeight

/-! # The diagonal of a displaced square in four overlapping cells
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


def squares (c : Quad → ℝ) := fun i => c i^2

omit [Fintype X] in
theorem square_norm (hu : ‖u‖ = 1) (s : Quad → I) (h : UnitRow c) (v : Wave X) :
    ‖blend u s (squares c) v‖ ≤ ‖v‖ := by
  rw [blend_apply]
  refine (norm_sum_le ..).trans_eq ?_
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,port_norm hu,squares,
    abs_pow,sq_abs,←sum_mul]
  rw [show ∑ i, c i^2 = 1 from h,one_mul]

omit [Fintype X] in
theorem square_self (u : Wave X) (s : Quad → I) (h : UnitRow c) :
    blend u s (squares c) u = copies (Label I) u := by
  rw [blend_apply]
  simp only [port_self,squares,←sum_smul,←Complex.ofReal_sum]
  rw [show ∑ i, c i^2 = 1 from h,Complex.ofReal_one,one_smul]

omit [Fintype X] in
theorem cross (hu : ‖u‖ = 1) (s : Quad → I) (h : UnitRow c) (x : X) (v : Wave X)
    (i : Quad) :
    ‖ann (addr s x i) (blend u s c v) - (c i : ℂ) • port u (cell s i) (ann x v)‖ ≤
      4*(‖ann x u‖*‖v‖) := by
  rw [blend_apply,map_sum]
  have ha : (c i:ℂ) • port u (cell s i) (ann x v) =
      ∑ j, if i = j then (c i:ℂ) • port u (cell s i) (ann x v) else 0 := by simp
  rw [ha,←sum_sub_distrib]
  refine four fun j => ?_
  by_cases hj : i = j
  · subst j
    simp only [addr,ite_true,map_smul,port_ann,sub_self,norm_zero]
    positivity
  · rw [ite_eq_right hj,sub_zero,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      addr,off_diag hu v (by exact fun ht => hj (congrArg Prod.fst ht))]
    exact mul_le_of_le_one_left (by positivity) (h.size j)

theorem off (hu : ‖u‖ = 1) (s : Quad → I) (h : UnitRow c) (x : X) :
    ‖lower (mode s c x) (lower (mode s c x) (copies (Label I) u)) -
      blend u s (squares c) (ann x (ann x u))‖ ≤ 16*‖ann x u‖^2 := by
  rw [mode_copies,mode_lower,blend_apply u s (squares c),←sum_sub_distrib]
  rw [show 16*‖ann x u‖^2=4*(4*(‖ann x u‖*‖ann x u‖)) by ring]
  refine four fun i => ?_
  rw [squares,Complex.ofReal_pow,sq,←smul_smul,←smul_sub,norm_smul,
    Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.size i)).trans (cross hu s h x _ i)

end Mosaic
end Moat
