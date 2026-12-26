module

public import Moat.SkeinField

/-! # Moving a displacement factor from the output or the input to the scalar symbol
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Skein

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

def kernel (w j : Index L) (u : Site L) := wave w j * conj (plane w.1 u)

theorem field_sum (A : Symbol L I) (T : Input L I E) (j : Index L) :
    field A T j = ∑ w, ∑ i, ∑ u, (kernel w j u * A w i) • T u i := by
  simp only [field,render,build,fourier,kernel,smul_sum,smul_smul]
  exact sum_congr rfl fun w _ => sum_congr rfl fun i _ => sum_congr rfl fun u _ => by
    rw [mul_comm (A w i),mul_assoc]

def tone (v j : Index L) (u : Site L) :=
  phase v.1 (j.1-u) * (phase v.2.1 j.2.1 * phase v.2.2 j.2.2)

theorem plane_move (k h x : Site L) : plane (k+h) x = phase h x * plane k x := by
  rw [plane,phase_comm (k+h),phase_add,phase_comm x h,phase_comm x k,plane]
  ring

theorem kernel_move (w h j : Index L) (u : Site L) :
    kernel (w+h) j u = kernel w j u * tone h j u := by
  simp only [kernel,wave,tone,Prod.fst_add,Prod.snd_add,plane_move,sub_eq_add_neg,
    phase_add,phase_neg,map_mul]
  ring

def delta (d : ℝ) (h : Index L) (A : Symbol L I) : Symbol L I :=
  fun w i => ((1/d:ℝ):ℂ)*(A w i - A (w-h) i)

theorem moved (d : ℝ) (h : Index L) (A : Symbol L I) (T : Input L I E) (j : Index L) :
    field (delta d h A) T j = ∑ w, ∑ i, ∑ u,
      (kernel w j u * A w i * (((1/d:ℝ):ℂ)*(1-tone h j u))) • T u i := by
  rw [field_sum]
  let c : ℂ := ((1/d:ℝ):ℂ)
  have he (w : Index L) (i : I) (u : Site L) :
      kernel w j u * delta d h A w i =
      kernel w j u * A w i * c - kernel w j u * A (w-h) i * c := by
    unfold delta c
    ring
  have he' (w : Index L) (i : I) (u : Site L) :
      kernel w j u * A w i * (c*(1-tone h j u)) =
      kernel w j u * A w i * c - kernel (w+h) j u * A w i * c := by
    rw [kernel_move]
    ring
  dsimp only [c] at he he'
  simp only [he,he',sub_smul,sum_sub_distrib]
  congr 1
  refine Fintype.sum_equiv (Equiv.subRight h) _ _ fun w => ?_
  simp only [Equiv.subRight_apply,sub_add_cancel]

@[simp] theorem zero_phase (u : Site L) : phase 0 u = 1 := by
  simp [phase,AddChar.map_zero_eq_one]

end Skein
end Moat
