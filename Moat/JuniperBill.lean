module

public import Moat.LindenBalance

/-! # Homogeneous bounds for counts, kinetic costs and radial tails
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Juniper
open Moat.Chords Moat.Across Moat.Spectral Moat.Side Moat.Aperture
variable {L N j : ℕ} [NeZero L] {ψ : Wave (Site L)}
    {x r s δ d h t A w ν κ J ξ θ α : ℝ}
local notation "𝑉" => volume L
local notation "𝑆" => edges L (16*δ^2) h

structure Size (ψ : Wave (Site L)) (N : ℕ) (ν κ : ℝ) : Prop where
  pos : 0 < ν
  low : 0 < κ
  count : (N:ℝ) ≤ ν^2*𝑉
  energy : kinetic ψ ≤ κ^2*𝑉

variable (p : Size ψ N ν κ)
include p

theorem Size.spin (o : Bool) : Size (Canopy.look o ψ) N ν κ :=
  ⟨p.pos,p.low,p.count,(Canopy.energy ψ o).trans_le p.energy⟩

theorem Size.base : √N ≤ ν*√𝑉 := by
  exact (sqrt_le_sqrt p.count).trans_eq (by rw [sqrt_mul (sq_nonneg _),sqrt_sq p.pos.le])

theorem Size.root : √(kinetic ψ) ≤ κ*√𝑉 := by
  exact (sqrt_le_sqrt p.energy).trans_eq (by rw [sqrt_mul (sq_nonneg _),sqrt_sq p.low.le])

theorem Size.pair : √(kinetic ψ*N) ≤ κ*ν*𝑉 := by
  have hh := p.low
  rw [sqrt_mul (kinetic_nonneg _)]
  refine (mul_le_mul p.root p.base (sqrt_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,mul_self_sqrt (volume_pos _).le]

theorem Size.cost (_hs : 0 < s) : cost ψ s ≤ κ/√s*𝑉 := by
  have hv := volume_pos L
  rw [Spectral.cost,sqrt_div (mul_nonneg hv.le (kinetic_nonneg _)),sqrt_mul hv.le]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left p.root (sqrt_nonneg _))
    (sqrt_nonneg s)).trans_eq ?_
  rw [mul_left_comm,mul_self_sqrt hv.le];ring

def radial (ν κ d h : ℝ) := √d*(κ/√h)+κ*ν/h

theorem Size.toll (hh : 0 < h) (d : ℝ) : toll ψ N d h ≤ radial ν κ d h*𝑉 := by
  exact (add_le_add (mul_le_mul_of_nonneg_left (p.cost hh) (sqrt_nonneg d))
    (div_le_div_of_nonneg_right p.pair hh.le)).trans_eq (by unfold radial;ring)

end Juniper
end Moat
