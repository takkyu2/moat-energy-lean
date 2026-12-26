module

public import Moat.RulerSizes
public import Moat.PatchSize

/-! # Logarithmic ladder length and rounding bounds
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
namespace Base
variable (s : Base L x y)
include s

theorem ceiling (n : ℕ) :
    Range s (⌈y^n⌉₊:ℝ) 0 0 n ((n:ℤ)+1) := by
  have hy := one_le_pow₀ (n:=n) s.one
  have hn : Exact s (y^n) 0 0 n := by simpa only [zpow_natCast] using s.power (n:ℤ)
  have ht : (⌈y^n⌉₊:ℝ) ≤ y^n*y := by
    have he := Nat.ceil_lt_add_one (zero_le_one.trans hy)
    linarith only [hy,he,mul_le_mul_of_nonneg_left s.two (zero_le_one.trans hy)]
  have hb : Exact s (y^n*y) 0 0 ((n:ℤ)+1) := by
    rw [←pow_succ]
    have ht := s.power ((n+1:ℕ):ℤ)
    rw [zpow_natCast,Int.natCast_succ] at ht
    exact ht
  exact hn.weaken (Nat.le_ceil _) ht hb

theorem ladder (hl : -log x ≤ y^2) : 1 ≤ 4^𝑱*x^2000 := by
  apply (div_le_iff₀ (by have := s.xpos; positivity : 0 < x^2000)).mp
  apply Patchwork.power
  rw [one_div,log_inv,log_pow]
  push_cast
  have hh : 2000*y^2 ≤ y^4 := ((s.C 2000).mul (s.log_base.pow 2)).le (s.log_base.pow 4)
  linarith only [hh,hl]

theorem steps {f g : ℝ} (hl : -log x ≤ y^2) (hf : 0 < f)
    (hg : g*x^2000 ≤ f) : g ≤ 4^𝑱*f := by
  have hp := s.xpos
  by_cases h : 0 ≤ g
  · have hh := mul_le_mul_of_nonneg_left (s.ladder hl) h
    have hi := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (4:ℝ)^𝑱)
    linarith only [hh,hi]
  exact (le_of_not_ge h).trans (by positivity)

theorem log_bounds (hl : -log x ≤ y^2) : 1 ≤ log (1/𝛔) ∧ log (1/𝛔) ≤ y^4 := by
  constructor
  · exact Patchwork.log_four.trans (Real.log_le_log (by norm_num)
      ((s.C 4).le (s.unit.div s.floor)))
  have hx := s.xpos
  have hy := s.pos
  rw [one_div,log_inv,log_mul (by positivity) (by positivity),log_pow,log_zpow]
  push_cast
  have h₁ : 800*y^2 ≤ y^3 := ((s.C 800).mul (s.log_base.pow 2)).le (s.log_base.pow 3)
  have h₂ : 2000000000*y ≤ y^3 := ((s.C 2000000000).mul s.log_base).le (s.log_base.pow 3)
  have h₃ : 2*y^3 ≤ y^4 := ((s.C 2).mul (s.log_base.pow 3)).le (s.log_base.pow 4)
  linarith only [hl,log_le_sub_one_of_pos hy,h₁,h₂,h₃]

theorem log_width : 1 ≤ log (1/𝒘) :=
  Patchwork.log_four.trans (Real.log_le_log (by norm_num) ((s.C 4).le (s.unit.div s.width)))

end Base

end Ruler
end Moat
