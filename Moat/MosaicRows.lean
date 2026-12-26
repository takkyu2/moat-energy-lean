module

public import Moat.Mosaic

/-! # Local mixing of four translated block decompositions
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


abbrev Quad := Bool × Bool
abbrev Label (I : Type) := Quad × I
abbrev Space (I X : Type) := Label I × X

def main : Quad := (false,false)
def cell (s : Quad → I) (i : Quad) : Label I := (i,s i)
def addr (s : Quad → I) (x : X) (i : Quad) : Space I X := (cell s i,x)

def mode (s : Quad → I) (c : Quad → ℝ) (x : X) (k : Space I X) :=
  ∑ i, (c i:ℂ)*row (addr s x i) k

def blend (u : Wave X) (s : Quad → I) (c : Quad → ℝ) : Wave X →ₗ[ℂ] Wave (Space I X) :=
  ∑ i, (c i:ℂ) • port u (cell s i)

def UnitRow (c : Quad → ℝ) : Prop := ∑ i, c i^2 = 1
def Main (c : Quad → ℝ) : Prop := ∀ i, c i = if i = main then 1 else 0
variable {s r : Quad → I} {c d : Quad → ℝ}

theorem UnitRow.size (h : UnitRow c) (i : Quad) : |c i| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow,sq_abs]
  exact (single_le_sum (f:=fun i => c i^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq h

omit [Fintype X] in
theorem blend_apply (u : Wave X) (s : Quad → I) (c : Quad → ℝ) (v : Wave X) :
    blend u s c v = ∑ i, (c i : ℂ) • port u (cell s i) v := by
  simp only [blend,LinearMap.sum_apply,LinearMap.smul_apply]

theorem mode_at (h : UnitRow c) (s : Quad → I) (x : X) :
    overlap (mode s c x) (mode s c x) = 1 := by
  have ha (i) : mode s c x (addr s x i) = (c i : ℂ) := by
    have he (j : Quad) : (i = j ∧ s i = s j) ↔ i = j := ⟨And.left,fun h => ⟨h,congrArg s h⟩⟩
    simp [mode,row,addr,cell,he]
  conv => lhs;rw [overlap];arg 2;ext k;lhs;rw [mode]
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [←mul_sum]
  change ∑ i, (c i:ℂ)*overlap (row (addr s x i)) (mode s c x) = _
  simp only [row_left,ha,Complex.conj_ofReal,←sq]
  exact_mod_cast h

theorem disjoint_mode (hr : ∀ i, s i ≠ r i ∨ x ≠ y) (c d : Quad → ℝ) :
    overlap (mode s c x) (mode r d y) = 0 := by
  unfold overlap mode
  simp only [map_sum,map_mul,sum_mul,mul_sum]
  refine sum_eq_zero fun k _ => sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  by_cases hi : k = addr s x i
  · have he : addr s x i ≠ addr r y j := by
      intro h
      have hi : i = j := congrArg (fun a : Space I X => a.1.1) h
      subst j
      exact (hr i).elim (fun h' => h' (congrArg (fun a => a.1.2) h))
        (fun h' => h' (congrArg Prod.snd h))
    simp [row,hi,he]
  · simp [row,hi]

theorem mode_lower (s : Quad → I) (c : Quad → ℝ) (x : X) (χ : Wave (Space I X)) :
    lower (mode s c x) χ = ∑ i, (c i : ℂ) • ann (addr s x i) χ := by
  rw [lower_apply]
  simp only [mode,sum_smul,←smul_smul]
  rw [sum_comm]
  simp_rw [←smul_sum,←lower_apply,row_lower]

theorem mode_copies (s : Quad → I) (c : Quad → ℝ) (x : X) (u : Wave X) :
    lower (mode s c x) (copies (Label I) u) = blend u s c (ann x u) := by
  rw [mode_lower,blend_apply]
  simp only [addr,copies_ann]

end Mosaic
end Moat
