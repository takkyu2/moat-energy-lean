module

public import Moat.TansyFrame

/-! # Stability of the smoothed synthesis signal
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tansy
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {n : ℕ} {I : Type} [Fintype I]
    {k p q P ζ j : Site L} {o i : Bool} {X Z : Finset (Site L)}
    {t d r C u v R w σ θ e : ℝ} {φ : Momentum → ℝ}
local notation "𝑱" => Bool × Label L
local notation "𝜇" => distribution X n
local notation "𝛥" => (2*(n:ℝ)*u)

open Moat.Flux
local notation "𝑨" => run X (vector Z o) n
local notation "𝑮" => (constant*(𝛥/r)^2)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Bool → Site L → E}
    {T : Skein.Input L (Bool × Axial.Label L) E}


def view (X Z : Finset (Site L)) (n : ℕ) (T : Skein.Input L (Bool × Axial.Label L) E)
    (o : Bool) (ζ : Site L) :=
  ∑ j, (run X (vector Z o) n ζ j:ℂ) • modes T ζ j

theorem eq_restore (Z : Finset (Site L)) (T : Skein.Input L (Bool × Axial.Label L) E)
    (o : Bool) (ζ : Site L) :
    Holly.restore Z T o ζ = ∑ j, (vector Z o ζ j:ℂ) • modes T ζ j := by
  rw [Fintype.sum_prod_type (α₁:=Bool)]
  cases o <;> simp [vector,Holly.restore]

theorem error (h : Frame r Z) (hx : 0 < (X.card:ℝ)) (hu : ∀ k ∈ X, gap k 0 ≤ u)
    (T : Skein.Input L (Bool × Axial.Label L) E) (n : ℕ) (o : Bool) (ζ : Site L) :
    ‖view X Z n T o ζ-Holly.restore Z T o ζ‖^2 ≤
      (constant*((2*(n:ℝ)*u)/r)^2)*∑ j, ‖modes T ζ j‖^2 := by
  rw [eq_restore,view,← sum_sub_distrib]
  simp only [← sub_smul,← Complex.ofReal_sub]
  exact (Lagoon.dual _ _).trans (mul_le_mul_of_nonneg_right (close h hx hu o ζ n)
    (sum_nonneg fun _ _ => sq_nonneg _))

def discrepancy (a : ℝ) (X Z : Finset (Site L)) (n : ℕ)
    (T : Skein.Input L (Bool × Label L) E) (Y : Bool → Site L → E) :=
  ∑ ζ, ∑ o, ‖((2*a:ℝ):ℂ) • view X Z n T o ζ - fourier (Y o) ζ‖^2

omit [Fintype I] in
theorem blend (h : Frame r Z) (hx : 0 < (X.card:ℝ)) (hu : ∀ k ∈ X, gap k 0 ≤ u)
    (a : ℝ) (n : ℕ) (T : Skein.Input L (Bool × Label L) (Wave I))
    (Y : Bool → Site L → Wave I) :
    discrepancy a X Z n T Y ≤ 2*Holly.mismatch a Z T Y +
      4*(2*a)^2*(constant*((2*(n:ℝ)*u)/r)^2)*Skein.raw T := by
  rw [discrepancy,Holly.mismatch,← Holly.mass,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun ζ _ => ?_
  have he (o : Bool) := Coral.sq_add (Holly.offset a Z T Y o ζ)
    (((2*a:ℝ):ℂ) • (view X Z n T o ζ - Holly.restore Z T o ζ))
  have ht (o : Bool) := mul_le_mul_of_nonneg_left (error h hx hu T n o ζ) (sq_nonneg (2*a))
  have he₁ (o : Bool) := he o
  have id (o : Bool) : Holly.offset a Z T Y o ζ +
      ((2*a:ℝ):ℂ) • (view X Z n T o ζ-Holly.restore Z T o ζ) =
      ((2*a:ℝ):ℂ) • view X Z n T o ζ - fourier (Y o) ζ := by
    rw [Holly.offset,smul_sub]; abel
  simp only [id,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at he₁
  rw [Fintype.sum_bool,Fintype.sum_bool]
  linarith only [he₁ true,he₁ false,ht true,ht false]

end Tansy
end Moat
