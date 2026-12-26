module

public import Moat.SkeinLegs

/-! # The four momentum transform and the exact total momentum fiber bound
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Verbena

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}


abbrev Index (L : ℕ) := Site L × Skein.Index L
abbrev Symbol (L : ℕ) (I : Type) := Index L → I → ℂ
abbrev Input := Skein.Input

def wave (w j : Index L) := plane w.1 j.1 * Skein.wave w.2 j.2

def render (V : Index L → E) (j : Index L) :=
  ∑ w, wave w j • V w

def build (A : Symbol L I) (T : Input L I E) (w : Index L) :=
  ∑ i, A w i • fourier (fun u => T u i) w.1

def field (A : Symbol L I) (T : Input L I E) := render (build A T)

theorem render_eq (V : Index L → E) (x : Site L) (s : Skein.Index L) :
    render V (x,s) = synth (fun k => Skein.render (fun u => V (k,u)) s) x := by
  rw [render,Fintype.sum_prod_type (α₁:=Site L)]
  simp only [wave,Skein.render,synth,smul_sum,smul_smul]

theorem isometry (V : Index L → E) :
    (∑ j, ‖render V j‖^2) = ∑ w, ‖V w‖^2 := by
  rw [Fintype.sum_prod_type (α₁:=Site L),sum_comm]
  simp_rw [render_eq,synth_parseval]
  rw [sum_comm,Fintype.sum_prod_type (α₁:=Site L) (α₂:=Skein.Index L)]
  exact sum_congr rfl fun k _ => Skein.isometry (fun u => V (k,u))

def Quota (A : Symbol L I) (B : ℝ) :=
  ∀ k, ∑ s : Skein.Index L, ∑ i, ‖A (k,s) i‖^2 ≤ B

theorem estimate {A : Symbol L I} (h : Quota A B) (T : Input L I E) :
    (∑ j, ‖field A T j‖^2) ≤ B * ∑ u, ∑ i, ‖T u i‖^2 := by
  have he : (∑ k, ∑ i, ‖fourier (fun u => T u i) k‖^2) = ∑ u, ∑ i, ‖T u i‖^2 := by
    rw [sum_comm]
    simp_rw [parseval]
    rw [sum_comm]
  rw [field,isometry,←he,mul_sum,Fintype.sum_prod_type (α₁:=Site L)]
  refine sum_le_sum fun k _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h k) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun s _ => Skein.dot (A (k,s)) (fun i => fourier (fun u => T u i) k)

end Verbena
end Moat
