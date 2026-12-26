module

public import Moat.RulerRates

/-! # Uniform control of the full radial replacement including the first interval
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
variable {a h : ℝ} {j n : ℕ}
local notation "𝒲" => Trellis.Widths L h 𝒖 𝝉 𝒂 (3*𝛔) 𝒔 j n 𝑱
local notation "𝑻" => (4^n*𝝉)
local notation "𝑪" => Conduit.frameBudget
local notation "𝑯" => (2*𝛂)
local notation "𝒢" => (4*(Axial.fee 1/𝒕₁^2+𝑭*𝒃₀/𝒏))
local notation "𝑫₁" => (Patchwork.budget 𝑯 𝑪/𝒔)
local notation "𝑸" => Trellis.baseCost L 𝑯 𝑪 𝑩 𝜈 𝒔 𝑻
local notation "𝑹₁" => Trellis.rate L 𝑯 𝑫₁ 𝜈 𝒖
local notation "𝑶" => Trellis.outerCost L 𝑯 𝒓 𝑫₁ 𝜈 𝒂 (3*𝛔)
local notation "𝓚" => Trellis.charge L N j n 𝑱 𝑯 𝒓 𝑪 𝑩 𝜈 𝒔 h 𝒖 𝝉 𝒂 (3*𝛔)
theorem charge_mono {e f : ℝ} (hq : 0 < 𝑸) (hr : 0 < 𝑹₁) (ho : 0 < 𝑶)
    (he : e ≤ f) : 𝓚 e ≤ 𝓚 f := by
  unfold Trellis.charge
  dsimp only
  gcongr

namespace Particles
variable {s : Base L x y} (q : Particles s N)
include q

theorem charge_bound (hy : ample a y)
    (hj : 1 ≤ j) (hj' : (j:ℝ)+1 ≤ y^5) (hn : 1 ≤ n) (hn' : (n:ℝ)+1 ≤ y^5)
    (hm : 𝒎 ≤ h) (hu : h ≤ 4*𝒎) (w : 𝒲) (ht : 𝑻 ≤ 4*(4*𝒂)) :
    Range s (𝓚 (x^4000*𝑽)) 2 2000 (-1200000000) (-8000000) := by
  have hQ := s.central hy w ht
  have hR := s.motion_cost hy
  have hO := s.outer_rate hy
  have he := s.ceiling_energy.sqrt
  have hi := ((s.ceiling 4).sqrt.mul he)
  have h₁ := ((s.C 16).mul (hQ.add hR)).mul ((s.depth_bound hn hn').sqrt.mul he)
  have h₂ := (hQ.mul (s.initial hm hu)).mul q.number.sqrt
  have h₃ := ((s.C 8).mul hQ).mul ((s.depth_bound hj hj').sqrt.mul he)
  have h₄ := ((s.C 8).mul hR).mul hi
  have h₅ := (s.C 2).mul (((s.C 4).mul hO).mul hi)
  exact ((h₁.add ((h₂.add h₃).add h₄)).add h₅).adapt

theorem radial_error (hy : ample a y)
    (hj : 1 ≤ j) (hj' : (j:ℝ)+1 ≤ y^5) (hn : 1 ≤ n) (hn' : (n:ℝ)+1 ≤ y^5)
    (hm : 𝒎 ≤ h) (hu : h ≤ 4*𝒎) (w : 𝒲) (ht : 𝑻 ≤ 4*(4*𝒂))
    {e : ℝ} (he : e ≤ x^4000*𝑽) : √𝒢*𝓚 e ≤ 𝒆*𝑹 := by
  have hd := charge_mono (j:=j) (h:=h) (N:=N) (s.central hy w ht).pos
    (s.motion_cost hy).pos (s.outer_rate hy).pos he
  have hh := q.charge_bound hy hj hj' hn hn' hm hu w ht
  exact (mul_le_mul_of_nonneg_left hd (sqrt_nonneg _)).trans
    ((s.main_weight.sqrt.mul hh).le (s.tolerance.mul s.total))

end Particles

end Ruler
end Moat
