module

public import Moat.AxialFourier

/-! # Maximum and diagonal of the normalized spatial kernel
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Axial
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
open Moat.Pane
variable {x y z i j : Site L} {f g : Site L → ℝ} {X P H : ℝ}
open Moat.EdgeMask Moat.Shear
variable {o : Bool} {θ R u : ℝ}

def peak (Z : Finset (Site L)) :=
  volume L*((√(normSq Z))⁻¹ * frac Z)^2

theorem peak_ge (h : Frame r Z) : frac Z ≤ peak Z := by
  have hp := pos h
  have hv := volume_pos L
  have hi := h.pos
  rw [peak,mul_pow,inv_pow,sq_sqrt hp.le,frac]
  field_simp
  exact upper h

theorem peak_le (h : Frame r Z) : peak Z ≤ 4000000 * frac Z := by
  have hp := pos h
  have hv := volume_pos L
  have hi := h.pos
  rw [peak,mul_pow,inv_pow,sq_sqrt hp.le,frac]
  field_simp
  linarith only [lower h]

theorem factor (Z : Finset (Site L)) (x y : Site L) :
    packet (weightFn Z) x y =
      ((√(normSq Z))⁻¹:ℝ) * (brick Z x y ^ 3 * Moat.kernel Z x y) := by
  rw [←base_eq,←soften_packet]
  simp only [packet,weightFn,Pane.kernel,Complex.ofReal_mul,mul_assoc,mul_sum]

theorem estimate (h : Frame r Z) (x y : Site L) :
    window Z x y ≤ peak Z := by
  rw [window,peak,factor,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (√(normSq Z))⁻¹),norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_left _ (volume_pos L).le
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (brick_le h.pos x y))).trans (kernel_max ..)

theorem diagonal (h : Frame r Z) (x : Site L) : window Z x x = peak Z := by
  have he : Moat.kernel Z x x = (frac Z:ℂ) := by
    simp only [Moat.kernel,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      plane_norm,sum_const,nsmul_eq_mul]
    unfold frac volume
    push_cast
    ring
  rw [window,peak,factor,Valve.brick_self h.pos,one_pow,one_mul,he,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (frac_pos h.pos),abs_of_nonneg (by positivity : 0 ≤ (√(normSq Z))⁻¹)]

end Axial
end Moat
