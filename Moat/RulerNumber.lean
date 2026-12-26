module

public import Moat.RulerGrid
public import Moat.PatchCharge

/-! # Rounded particle counts and the kinetic ceiling
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ruler
open Moat.Quill Moat.Chords Moat.Spectral Moat.Cloud Moat.Pane Moat.Aperture
variable {L N : ℕ} {x y θ p : ℝ}
local notation "𝒛" => sizes L x y θ p
local notation "𝒔" => (x^800*y^(1000000000:ℤ))
local notation "𝒗" => (p+16*𝒔)
local notation "𝑽" => volume L
local notation "𝒁" => pieces L 𝒔
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝒘" => (x^800/y)
local notation "𝛂" => (y^(-100000:ℤ))
local notation "𝒅" => (x^400*y^(-1000:ℤ))
local notation "𝛔" => (x^800*y^(-2000000000:ℤ))
local notation "𝒖" => (x^800*y^(-2500000000:ℤ))
local notation "𝒃" => (y^(10000000:ℤ))
local notation "𝒕" => (x^1200*y^(400:ℤ))
local notation "𝜈" => (2*x^800)
local notation "𝒎" => (2*x^1200)
local notation "𝒏" => x^1600
set_option exponentiation.threshold 6000

local notation "𝑱" => ⌈y^4⌉₊
local notation "𝒂" => (𝒃*𝒘/4)
local notation "𝝉" => (16*𝒖)
local notation "𝑨" => (x^400*y^(200:ℤ))
local notation "𝑹" => (𝒏*𝑽)
set_option maxHeartbeats 600000
structure Particles (s : Base L x y) (N : ℕ) : Prop where
  low : (1-𝒆)*𝑹 ≤ N
  high : (N:ℝ) ≤ (1+𝒆)*𝑹

namespace Base
variable (s : Base L x y)
include s

theorem total : Exact s 𝑹 2 1600 0 := s.density.mul s.volume_bound
theorem ceiling_energy : Exact s (x^4000*𝑽) 2 4000 0 :=
  (s.axis.pow _).mul s.volume_bound
theorem eps_half : 𝒆 ≤ 1/2 := s.tolerance.le (s.unit.div (s.C 2))
theorem nu_sq : 𝜈^2*𝑽 = 4*𝑹 := by ring

end Base

namespace Particles
variable {s : Base L x y} (q : Particles s N)
include q

theorem below : 𝑹/2 ≤ N := by
  refine le_trans ?_ q.low
  linarith only [mul_le_mul_of_nonneg_right s.eps_half s.total.pos.le]

theorem above : (N:ℝ) ≤ 2*𝑹 :=
  q.high.trans (mul_le_mul_of_nonneg_right (by linarith only [s.eps_le]) s.total.pos.le)

theorem number : Range s (N:ℝ) 2 1600 (-1) 1 :=
  (s.total.div (s.C 2)).weaken q.below q.above ((s.C 2).mul s.total)

theorem high_count : (N:ℝ) ≤ 2*𝒏*𝑽 := by rw [mul_assoc];exact q.above
theorem nu_count : (N:ℝ) ≤ 𝜈^2*𝑽 := by
  rw [s.nu_sq]
  exact q.above.trans (by linarith only [s.total.pos])

theorem energy_count : x^4000*𝑽 ≤ 𝒎^2*N := by
  have hh := mul_le_mul_of_nonneg_left q.below (show 0 ≤ 𝒎^2 by positivity)
  refine le_trans ?_ hh
  rw [show 𝒎^2*(𝑹/2) = 2*(x^4000*𝑽) by ring]
  linarith only [s.ceiling_energy.pos]

theorem bound [NeZero L] {ψ : Wave (Site L)} (he : kinetic ψ ≤ x^4000*𝑽) :
    Patchwork.bound N ψ 𝒖 𝜈 := by
  have hi := (div_le_div_of_nonneg_right he (sq_nonneg 𝒖)).trans
    ((s.ceiling_energy.div (s.shift.pow 2)).le s.total)
  unfold Patchwork.bound
  rw [s.nu_sq]
  linarith only [q.above,hi,s.total.pos]

end Particles

end Ruler
end Moat
