module

public import Moat.RulerGrid
public import Moat.SpokeScale
public import Moat.TrellisCenter

/-! # Geometric progressions with simultaneous endpoint and length bounds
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
namespace Base
variable (s : Base L x y)
include s

theorem length : ((𝑱+1:ℕ):ℝ)+1 ≤ y^5 := by
  have h := Nat.ceil_lt_add_one (show (0:ℝ) ≤ y^4 by positivity)
  have h₀ : 4 ≤ y^4 := (s.C 4).le (s.log_base.pow 4)
  have h₁ : 2*y^4 ≤ y^5 := ((s.C 2).mul (s.log_base.pow 4)).le (s.log_base.pow 5)
  push_cast
  linarith only [h,h₀,h₁]

theorem climb {f g : ℝ} (hl : -log x ≤ y^2) (hf : 0 < f)
    (hfg : f ≤ g) (hg : g*x^2000 ≤ f) :
    ∃ i : ℕ, 1 ≤ i ∧ (i:ℝ)+1 ≤ y^5 ∧ g ≤ 4^i*f ∧ 4^i*f ≤ 4*g := by
  obtain ⟨k,hk,b,h₁,h₂,he⟩ := Spoke.choose hf hfg (s.steps hl hf hg)
  refine ⟨k+1,Nat.succ_pos _,(add_le_add (Nat.cast_le.mpr
    (Nat.succ_le_succ hk)) (le_refl (1:ℝ))).trans s.length,?_⟩
  rw [he,pow_succ,mul_assoc,mul_left_comm (4:ℝ) ((4:ℝ)^k)]
  exact ⟨mul_le_mul_of_nonneg_left h₂ (by positivity),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (by positivity)⟩

theorem target : Range s 𝒂 0 800 9999998 9999999 :=
  (s.extent.mul s.width).div (s.C 4)
theorem inner_radius : Range s 𝝉 0 800 (-2500000000) (-2499999999) :=
  (s.C 16).mul s.shift

theorem telescope (hl : -log x ≤ y^2) :
    ∃ n : ℕ, 1 ≤ n ∧ (n:ℝ)+1 ≤ y^5 ∧
      Trellis.Widths L 𝒖 𝒖 𝝉 𝒂 (3*𝛔) 𝒔 2 n 𝑱 ∧ 4^n*𝝉 ≤ 4*(4*𝒂) := by
  have hh := s.inner_radius
  have ht := (s.C 4).mul s.target
  obtain ⟨n,hn,hk,he,hu⟩ := s.climb hl hh.pos (hh.le ht) ((ht.mul (s.axis.pow 2000)).le hh)
  have hb := (s.C 3).mul s.floor
  have hd : 14*𝒖 ≤ 𝝉 := mul_le_mul_of_nonneg_right (by norm_num) s.shift.pos.le
  refine ⟨n,hn,hk,⟨s.shift.pos,s.unit.le (s.shift.mul s.box_bound),le_rfl,hd,?_,
    hh.le s.target,hb.pos,s.unit.le (hb.mul s.box_bound),hb.le s.target,he,
    hu.trans (((s.C 4).mul ht).le s.radial),?_⟩,hu⟩
  · norm_num
  exact s.steps hl hh.pos (((s.C 3).mul (s.axis.pow 2000)).le hh)
end Base

end Ruler
end Moat
