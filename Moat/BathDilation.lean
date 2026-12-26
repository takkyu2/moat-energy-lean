module

public import Moat.Lift

/-! # Dilating a family of observed modes without any occupation cutoff
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bath
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
    {L N M : ℕ} [NeZero L] {u : Repulsion} {n μ U : ℝ}
    {ψ φ : Wave (Site L)}


def row (i : X) : X → ℂ := fun j => if j = i then 1 else 0

theorem row_left (x : X) (v : X → ℂ) : overlap (row x) v = conj (v x) := by
  simp [row,overlap]

theorem row_right (v : X → ℂ) (x : X) : overlap v (row x) = v x := by
  simp [row,overlap]

theorem row_lower (x : X) (ψ : Wave X) : lower (row x) ψ = ann x ψ := by
  simp [lower_apply,row,ite_smul]

def proj (f : X → Y → ℂ) (i j : Y) : ℂ := ∑ x, conj (f x i)*f x j

def dilate (f : X → Y → ℂ) (i : Y) : X ⊕ Y → ℂ :=
  Sum.elim (fun x => conj (f x i)) (row i - proj f i)

variable {f : X → Y → ℂ}

omit [Fintype Y] in
theorem proj_symm (f : X → Y → ℂ) (i j : Y) :
    conj (proj f j i) = proj f i j := by
  simp [proj,mul_comm]

theorem proj_sq (h : Lift.Ortho f) (i j : Y) :
    overlap (proj f i) (proj f j) = proj f i j := by
  have a (x : X) : overlap (f x) (proj f j) = f x j := by
    simp only [overlap,proj,map_sum,map_mul,starRingEnd_self_apply,mul_sum]
    rw [sum_comm]
    simp_rw [mul_left_comm (f x _) (f _ j),←mul_sum]
    change ∑ k, f k j * overlap (f x) (f k) = _
    simp [h _ _]
  unfold overlap
  conv => lhs;arg 2;ext k;lhs;rw [proj]
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [←mul_sum]
  change ∑ x, conj (f x i)*overlap (f x) (proj f j) = _
  simp only [a,proj]

theorem ortho (h : Lift.Ortho f) : Lift.Ortho (dilate f) := by
  intro i j
  rw [overlap,Fintype.sum_sum_type]
  simp only [dilate,Sum.elim_inl,Sum.elim_inr,starRingEnd_self_apply,Pi.sub_apply,map_sub,
    sub_mul,mul_sub,sum_sub_distrib]
  change proj f i j + ((overlap (row i) (row j) - overlap (proj f i) (row j)) -
    (overlap (row i) (proj f j) - overlap (proj f i) (proj f j))) = _
  rw [row_right,row_left,proj_symm,row_right,proj_sq h]
  simp only [row,eq_comm (a:=j) (b:=i)]
  ring

theorem observed (f : X → Y → ℂ) (x : X) (ψ : Wave Y) :
    ann (Sum.inl x) (Lift.lift (dilate f) ψ) =
      Lift.lift (dilate f) (lower (f x) ψ) := by
  rw [←row_lower,Lift.lift_lower]
  have ha : Lift.pull (dilate f) (row (.inl x)) = f x := by
    ext i
    rw [Lift.pull,row_left]
    simp [dilate]
  rw [ha]

end Bath
end Moat
