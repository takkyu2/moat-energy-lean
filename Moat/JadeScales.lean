module

public import Moat.LaurelResult
public import Moat.CoralResult

/-! # The low-frequency test on the dilute grid
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Jade
open Moat.Ruler Moat.Chords Moat.Cloud Moat.Aperture Moat.Laurel
variable {L N : ℕ} [NeZero L] {x y θ p τ δ η a D : ℝ}
    {n : ℕ} {ψ : Wave (Site L)} {s : Base L x y}
local notation "𝒔" => (x^800*y^(1000000000:ℤ))
local notation "𝒗" => (p+16*𝒔)
local notation "𝑽" => volume L
local notation "𝒁" => pieces L 𝒔
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝒘" => (x^800/y)
local notation "𝛂" => (y^(-100000:ℤ))
local notation "𝒖" => (x^800*y^(-2500000000:ℤ))
local notation "𝒃" => (y^(10000000:ℤ))
local notation "𝒕" => (x^1200*y^(400:ℤ))
local notation "𝒏" => x^1600
local notation "𝑱" => ⌈y^4⌉₊
local notation "𝒓" => (1+𝒆)
local notation "𝑰₁" => Contour.phaseI
local notation "𝑪" => Truncated.cost a ψ
local notation "𝔘" => primary s θ p n
local notation "𝔙" => rear s θ p n
local notation "𝑼" => Stem.input 𝒓 𝔘 ψ
local notation "𝔓" => (profile L x y)
local notation "𝖊" => Laurel.error a D y
local notation "𝜇" => Tray.distribution (Cloud.part L 𝒖) 8
set_option exponentiation.threshold 6000
set_option maxHeartbeats 800000


def mask (L : ℕ) [NeZero L] (w τ : ℝ) := Screen.χ (pieces L (τ*w)) (τ*w)

omit [NeZero L] in
theorem zone (s : Base L x y) (hη : 𝒆 ≤ η) (hη' : η ≤ 1/100) :
    Coral.Zone 𝒘 η (2*𝛂) 𝒃 := by
  refine ⟨s.width.pos,?_,s.eps.trans_le hη,hη',?_,?_⟩
  · exact (s.width.le ((s.tolerance.pow 2).div (s.C 8))).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ s.eps.le hη 2) (by norm_num))
  · exact ((s.C 2).mul s.cross).le (s.unit.div (s.C 4))
  exact (s.unit.le (s.tolerance.mul s.extent)).trans
    (mul_le_mul_of_nonneg_right hη s.extent.pos.le)

theorem clouded (s : Base L x y) (hη : 𝒆 ≤ η) : Coral.Clouded 𝜇 η 𝒘 := by
  have hv := volume_pos L
  have hu := s.shift.pos
  obtain ⟨hl,hs⟩ := part_bound (L:=L) hu (s.shift.le (s.unit.div (s.C 20)))
  have hp : 0 < ((Cloud.part L 𝒖).card:ℝ) := lt_of_lt_of_le (by positivity) hl
  refine ⟨Tray.nonnegative _ _,Tray.probability hp 8,?_⟩
  intro k hk
  have ht := Tray.width (t:=𝒖) (fun z hz => (mem_filter.mp (hs hz)).2) hk
  -- Only change the scalar. In particular, do not normalize the 2,500,000,000th power.
  rw [show (2 : ℝ) * ((8 : ℕ) : ℝ) = 16 by norm_num] at ht
  have hh : 16*𝒖 ≤ 𝒆*𝒘/2 :=
    ((s.C 16).mul s.shift).le ((s.tolerance.mul s.width).div (s.C 2))
  exact ht.trans (hh.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hη s.width.pos.le) (by norm_num)))

theorem admissible (s : Base L x y) (hτ : 𝒆 ≤ τ) (hτ' : τ ≤ 1) :
    Admissible (τ*𝒘) (pieces L (τ*𝒘)) := by
  have hw := s.width.pos
  have ht := s.eps.trans_le hτ
  refine Cloud.admissible (by positivity) ?_ ?_
  · exact (mul_le_of_le_one_left hw.le hτ').trans (s.width.le (s.unit.div (s.C 20)))
  exact (s.unit.le ((s.tolerance.mul s.width).mul s.box_bound)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ hw.le) (by positivity))

theorem screen (s : Base L x y) (hτ : 𝒆 ≤ τ) (hτ' : τ ≤ 1) :
    Sieve.Bounded (mask L 𝒘 τ) ∧
    (∀ P, gap P 0 ≤ τ*𝒘 → mask L 𝒘 τ P = 1) ∧
    (∀ P, 18*(τ*𝒘) < gap P 0 → mask L 𝒘 τ P = 0) := by
  have hh := admissible s hτ hτ'
  have hv := plateau_values hh.2.1 hh.2.2.1
  refine ⟨Sieve.screen hh,fun P h => hv.2.1 P ?_,hv.2.2⟩
  linarith only [h,mul_pos (s.eps.trans_le hτ) s.width.pos]

end Jade
end Moat
