module

public import Moat.MapleKernels

/-! # The absolute sum of shifted packet differences via two projector errors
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

def delta (σ : Site L → ℝ) (x y : Site L) :=
  ∑ u, ‖packet σ x u-packet σ y u‖

theorem project (hz : 0 < (Z.card:ℝ)) (Y : Finset (Site L)) (x y : Site L) :
    (frac Z*delta (plateau Z Y) x y)^2 ≤
    2*frac Z*(∑ k ∈ Y, ‖plane k x-plane k y‖^2) +
    32*frac Y*(∑ k ∈ Z, ‖plane k x-plane k y‖^2) := by
  let k := fun W z u => ‖Moat.kernel (L:=L) W z u‖
  let d := fun W u => ‖Moat.kernel (L:=L) W x u - Moat.kernel W y u‖
  have hm (W z) : ∑ u, k W z u^2 = frac W := kernel_weight W z
  have hd (W) : ∑ u, d W u^2 = ∑ i ∈ W, ‖plane i x-plane i y‖^2 := squared W x y
  let A₁ := ∑ u, k Z x u*d Y u
  let A₂ := ∑ u, d Z u*k Y y u
  have h₁ : A₁^2 ≤ frac Z*(∑ i ∈ Y, ‖plane i x-plane i y‖^2) := by
    rw [←hm Z x,←hd]
    exact sum_mul_sq_le_sq_mul_sq univ (k Z x) (d Y)
  have h₂ : A₂^2 ≤ (∑ i ∈ Z, ‖plane i x-plane i y‖^2)*frac Y := by
    rw [←hm Y y,←hd]
    exact sum_mul_sq_le_sq_mul_sq univ (d Z) (k Y y)
  have he : frac Z*delta (plateau Z Y) x y ≤ A₁+4*A₂ := by
    unfold delta A₁ A₂
    rw [mul_sum,mul_sum,←sum_add_distrib]
    exact sum_le_sum fun u _ => (packet_bound (Y:=Y) hz x y u).trans_eq (by
      simp only [k,d,mul_assoc])
  have hp := frac_pos hz
  have ht : 0 ≤ delta (plateau Z Y) x y := sum_nonneg fun _ _ => norm_nonneg _
  apply (pow_le_pow_left₀ (mul_nonneg hp.le ht) he 2).trans
  linarith only [h₁,h₂,sq_nonneg (A₁-4*A₂)]

end Maple
end Moat
