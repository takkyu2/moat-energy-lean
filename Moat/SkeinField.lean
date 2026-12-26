module

public import Moat.TwillWeight
public import Moat.Band

/-! # Parseval with total momentum and two relative position variables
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

abbrev Index (L : ℕ) := Site L × Site L × Site L
abbrev Symbol (L : ℕ) (I : Type) := Index L → I → ℂ
abbrev Input (L : ℕ) (I E : Type) := Site L → I → E

def wave (w j : Index L) :=
  plane w.1 j.1 * (plane w.2.1 j.2.1 * plane w.2.2 j.2.2)

def render (V : Index L → E) (j : Index L) :=
  ∑ w, wave w j • V w

def build (A : Symbol L I) (T : Input L I E) (w : Index L) :=
  ∑ i, A w i • fourier (fun u => T u i) w.1

def field (A : Symbol L I) (T : Input L I E) := render (build A T)

theorem render_eq (V : Index L → E) (x y z : Site L) :
    render V (x,y,z) =
      synth (fun k => synth (fun p => synth (fun q => V (k,p,q)) z) y) x := by
  simp only [render,Fintype.sum_prod_type (α₁:=Site L),wave,synth,smul_sum,smul_smul,mul_assoc]

theorem double_sum (V : Site L → Site L → E) :
    (∑ y, ∑ z, ‖synth (fun p => synth (V p) z) y‖^2) =
      ∑ p, ∑ q, ‖V p q‖^2 := by
  rw [sum_comm]
  simp_rw [synth_parseval]
  rw [sum_comm]
  simp_rw [synth_parseval]

theorem isometry (V : Index L → E) :
    (∑ j, ‖render V j‖^2) = ∑ w, ‖V w‖^2 := by
  rw [Fintype.sum_prod_type (α₁:=Site L),sum_comm]
  have h (u : Site L × Site L) :
      (∑ x, ‖render V (x,u)‖^2) =
      ∑ k, ‖synth (fun p => synth (fun q => V (k,p,q)) u.2) u.1‖^2 := by
    obtain ⟨y,z⟩ := u
    simp_rw [render_eq,synth_parseval]
  simp_rw [h]
  rw [sum_comm,Fintype.sum_prod_type (α₁:=Site L) (α₂:=Site L × Site L)]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type (α₁:=Site L),Fintype.sum_prod_type (α₁:=Site L)]
  exact double_sum (fun p q => V (k,p,q))

def Quota (A : Symbol L I) (B : ℝ) :=
  ∀ k, ∑ p, ∑ q, ∑ i, ‖A (k,p,q) i‖^2 ≤ B

omit [NeZero L] in
theorem dot (f : I → ℂ) (v : I → E) :
    ‖∑ i, f i • v i‖^2 ≤ (∑ i, ‖f i‖^2) * ∑ i, ‖v i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  simp only [norm_smul]
  exact sum_mul_sq_le_sq_mul_sq ..

theorem estimate {A : Symbol L I} (h : Quota A B) (T : Input L I E) :
    (∑ j, ‖field A T j‖^2) ≤ B * ∑ u, ∑ i, ‖T u i‖^2 := by
  have he : (∑ k, ∑ i, ‖fourier (fun u => T u i) k‖^2) = ∑ u, ∑ i, ‖T u i‖^2 := by
    rw [sum_comm]
    simp_rw [parseval]
    rw [sum_comm]
  rw [field,isometry,←he,mul_sum,Fintype.sum_prod_type (α₁:=Site L)]
  refine sum_le_sum fun k _ => ?_
  rw [Fintype.sum_prod_type (α₁:=Site L)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h k) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun p _ => ?_
  rw [sum_mul]
  exact sum_le_sum fun q _ =>
    dot (A (k,p,q)) (fun i => fourier (fun u => T u i) k)

end Skein
end Moat
