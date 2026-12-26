module

public import Moat.RulerGrid
public import Moat.Mirror

/-! # Nine local modes, the two filters and their normalization constants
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
local notation "𝒓" => (1+𝒆)
local notation "𝒄" => (𝒏*y^(-20:ℤ))
local notation "𝒂₀" => (𝒏*y^(-32:ℤ))
local notation "𝒃₁" => (y^(-100:ℤ))
local notation "𝜷" => (y^(20:ℤ))
local notation "𝜷₀" => (y^(24:ℤ))
local notation "𝑩" => (y^(100:ℤ))
local notation "𝒘₁" => (x^800*y^(-3000:ℤ))
local notation "𝑫" => (y^(-10000:ℤ)/x^400)
local notation "𝑮" => (y^(200:ℤ))
local notation "𝑲" => (y^(10:ℤ))
local notation "𝑰" => Fin 9
local notation "𝑭" => Mirror.fee 𝑰 𝒓
local notation "𝒕₁" => (y^(-300000:ℤ))
local notation "𝛅" => (x^1601+x^4000/𝒕^2)
local notation "𝒇" => (64/(𝒖*L))
local notation "𝒉" => (y^(-50000000000:ℤ))
local notation "𝒃₀" => (𝒘*y^(10:ℤ))
namespace Base
variable (s : Base L x y)
include s

theorem dilation : Range s 𝒓 0 0 0 1 := (s.unit.add s.tolerance).adapt
theorem stretch : 1 < 𝒓 := lt_add_of_pos_right _ s.eps
theorem stretch_le : 𝒓 ≤ 2 := by linarith only [s.eps_le]

theorem mirror : Range s 𝑭 0 0 8 10 := by
  have hp := s.eps
  have he : 𝑭 = 18*𝒓/𝒆 := by
    unfold Mirror.fee
    rw [Fintype.card_fin]
    norm_num only [Nat.cast_ofNat]
    have hi : 1-1/𝒓 = 𝒆/𝒓 := by field_simp;ring
    rw [hi]
    field_simp
    <;> ring
  rw [he]
  exact ((s.C 18).mul s.dilation).div s.tolerance

theorem level : Exact s 𝒄 0 1600 (-20) := s.monomial _ _
theorem private_mass : Exact s 𝒂₀ 0 1600 (-32) := s.monomial _ _
theorem multiplier : Exact s 𝒃₁ 0 0 (-100) := s.power _
theorem weight : Exact s 𝜷 0 0 20 := s.power _
theorem local_weight : Exact s 𝜷₀ 0 0 24 := s.power _
theorem separator : Exact s 𝑫 0 (-400) (-10000) :=
  (s.power _).div (s.axis.pow _)
theorem gain : Exact s 𝑮 0 0 200 := s.power _
theorem budget_steps : Exact s 𝑲 0 0 10 := s.power _
theorem damp : Exact s 𝒕₁ 0 0 (-300000) := s.power _
theorem window_fee : Exact s 𝒃₀ 0 800 9 := s.width.mul s.budget_steps
theorem remote : Exact s 𝒉 0 0 (-50000000000) := s.power _

end Base

end Ruler
end Moat
