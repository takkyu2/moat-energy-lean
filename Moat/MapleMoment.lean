module

public import Moat.MapleEntry
public import Moat.MapleKernels

/-! # The spatial window controls increments of low-frequency projectors
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Maple
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {x y z u i j k l p q : Site L}
    {r t s α A B C d a b : ℝ} {Z Y W : Finset (Site L)} {f g σ : Site L → ℝ}
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
local notation "𝑉" => volume L
local notation "𝑷" => Pane.kernel
local notation "𝒲" => Axial.window

def diff (W : Finset (Site L)) (x y : Site L) :=
  ∑ k ∈ W, ‖plane k x-plane k y‖^2

theorem single (h : Frame r Z) (x k : Site L) :
    ∑ y, 𝒲 Z x y * ‖plane k x - plane k y‖^2 ≤
      (10^10*gap k 0/r)/𝑉 := by
  have hh := localized Z x (fun y => plane k y-plane k x)
  simp only [wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,plane_norm,
    ←sum_mul] at hh
  simp_rw [norm_sub_rev (plane k x)]
  rw [←hh,volume,inv_pow,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (entries h k 0) (sq_nonneg _)

theorem moment (h : Frame r Z) (hw : W ⊆ disk L d) (x : Site L) :
    ∑ y, 𝒲 Z x y * diff W x y ≤ (10^10*d/r)*frac W := by
  simp only [diff,mul_sum]
  rw [sum_comm]
  have hr := h.1
  have hv := volume_pos L
  calc
    _ ≤ ∑ _k ∈ W, (10^10*d/r)/𝑉 :=
      sum_le_sum fun k hk => (single h x k).trans (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mem_filter.mp (hw hk)).2 (by positivity)) hr.le) hv.le)
    _ = _ := by rw [sum_const,nsmul_eq_mul,frac];ring

end Maple
end Moat
