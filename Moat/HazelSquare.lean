module

public import Moat.StemModes

/-! # A regularized projection of the two orders of a kinetic source
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Hazel
open Moat.Chords Moat.Mirror Moat.Skein
variable {L : ℕ} [NeZero L] {I J E : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {w s t a b c d B : ℝ} {k p P : Site L} {χ f μ : Site L → ℝ}
  {H : J → Site L → ℝ} {T : Skein.Input L J E}
local notation "𝑉" => volume L
local notation "𝒈" => (fun k : Site L => g (momentum k))


def den (w s t : ℝ) := w^2 + s^2 + t^2

def bias (s t : ℝ) (u v : E) := (t:ℂ) • u - (s:ℂ) • v

def project (w s t : ℝ) (u v : E) :=
  u - ((t / den w s t : ℝ):ℂ) • bias s t u v

theorem den_swap (w s t : ℝ) : den w t s = den w s t := by unfold den;ring
theorem den_pos (hw : 0 < w) (s t : ℝ) : 0 < den w s t := by unfold den;positivity

theorem flip (s t : ℝ) (u v : E) : bias t s v u = -bias s t u v := by
  rw [bias,bias,neg_sub]

theorem conserve (w s t : ℝ) (u v : E) :
    (s:ℂ) • project w s t u v + (t:ℂ) • project w t s v u =
    (s:ℂ) • u + (t:ℂ) • v := by
  rw [project,project,den_swap w s t,flip s t u v]
  push_cast
  module

theorem scaled (z : ℂ) (w s t : ℝ) (u v : E) :
    project w s t (z • u) (z • v) = z • project w s t u v := by
  unfold project bias
  module

theorem norm_step (c : ℝ) (u v : E) :
    ‖u - (c:ℂ) • v‖^2 = ‖u‖^2 - 2*c*(⟪u,v⟫_ℂ).re + c^2*‖v‖^2 := by
  rw [norm_sub_sq (𝕜:=ℂ),norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    inner_smul_right]
  change _ - 2*((c:ℂ)*⟪u,v⟫_ℂ).re + _ = _
  rw [Complex.re_ofReal_mul,mul_assoc 2 c]

theorem pair_exact (hw : 0 < w) (s t : ℝ) (u v : E) :
    ‖project w s t u v‖^2 + ‖project w t s v u‖^2 +
      (den w s t+w^2)/den w s t^2 * ‖bias s t u v‖^2 =
    ‖u‖^2 + ‖v‖^2 := by
  let z := bias s t u v
  have hz : ‖z‖^2 = t*(⟪u,z⟫_ℂ).re-s*(⟪v,z⟫_ℂ).re := by
    rw [← inner_norm_sq]
    conv => lhs;arg 1;lhs;rw [show z = (t:ℂ) • u - (s:ℂ) • v from rfl]
    rw [inner_sub_left,inner_smul_left,inner_smul_left,Complex.sub_re,Complex.conj_ofReal,
      Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  have hd := den_pos hw s t
  rw [project,project,den_swap w s t,flip s t u v,norm_step,norm_step,norm_neg,inner_neg_right,Complex.neg_re]
  change _ + _ + _ * ‖z‖^2 = _
  field_simp
  unfold den
  unfold z at *
  linear_combination (2*(w^2+s^2+t^2)) * hz

theorem pair (hw : 0 < w) (s t : ℝ) (u v : E) :
    ‖project w s t u v‖^2 + ‖project w t s v u‖^2 +
      ‖bias s t u v‖^2/den w s t ≤ ‖u‖^2 + ‖v‖^2 := by
  rw [← pair_exact hw s t u v]
  apply add_le_add le_rfl
  have hd := den_pos hw s t
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg w) (sq_nonneg ‖bias s t u v‖)]

end Hazel
end Moat
