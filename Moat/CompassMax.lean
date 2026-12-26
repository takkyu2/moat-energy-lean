module

public import Moat.CompassArc

/-! # The largest Jacobian among the admissible discrete witnesses
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Compass

open Moat.Chords Moat.Atlas Moat.Shear Moat.Slant
variable {L : ℕ} [NeZero L] {k l q z P : Site L} {o : Bool}
  {u v a b c₀ t x y R α η σ r D e : ℝ}

def grade (α η σ : ℝ) (P : Site L) (i : Bool × Site L × Site L) :=
  if Arc α η σ i.1 P i.2.1 i.2.2 then jac i.1 i.2.2 else 0

def peak (α η σ : ℝ) (P : Site L) :=
  Classical.choose (exists_max_image univ (grade α η σ P) univ_nonempty)

def jacobian (α η σ : ℝ) (P : Site L) := grade α η σ P (peak α η σ P)

theorem greatest (h : Arc α η σ o P k l) :
    jac o l ≤ jacobian α η σ P := by
  have he := (Classical.choose_spec
    (exists_max_image univ (grade α η σ P) univ_nonempty)).2 (o,k,l) (mem_univ _)
  exact (show jac o l = grade α η σ P (o,k,l) by simp [grade,h]).trans_le he

theorem exists_arc (h : 0 < jacobian α η σ P) :
    ∃ o k l, Arc α η σ o P k l ∧ jac o l = jacobian α η σ P := by
  let i := peak α η σ P
  have hp : Arc α η σ i.1 P i.2.1 i.2.2 := by
    by_contra hn
    exact h.ne' (show grade α η σ P i = 0 by rw [grade,ite_eq_right hn])
  exact ⟨i.1,i.2.1,i.2.2,hp,(ite_eq_left hp).symm⟩

theorem jacobian_le (α η σ : ℝ) (P : Site L) :
    jacobian α η σ P ≤ 1 := by
  unfold jacobian grade
  split
  · exact s_range _
  exact zero_le_one

theorem jacobian_nonneg (α η σ : ℝ) (P : Site L) :
    0 ≤ jacobian α η σ P := by
  unfold jacobian grade
  split
  · exact abs_nonneg _
  exact le_rfl

end Compass
end Moat
