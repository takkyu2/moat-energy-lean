module

public import Moat.RulerFace

/-! # Summing all center and angular errors for the canonical density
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
local notation "𝑷" => (𝒏*y^(-60:ℤ))
local notation "𝑭₁" => Frost.amount 𝒔 𝒘₁ 𝒎 𝜈 𝑫 𝑮 𝑲
local notation "𝑱₁" => y^5
local notation "𝛋" => x^2000
local notation "𝛀" => (x^4000/𝒕^2)
local notation "𝚫" => (2*((8:ℕ):ℝ)*𝒖)
local notation "𝒩" => Juniper.error x 𝜈 𝑱₁ θ 𝑨 𝒕 𝒔 𝒂 (3*𝛂) 𝚫
namespace Choice
variable {s : Base L x y} (c : Choice s θ p)
include c

theorem annulus : Band s (Juniper.annulus 𝜈 𝛋 𝑱₁ θ 𝒕) (key 0 2200 0)
    (key 0 2000 2000) := by
  have ht := s.cap
  have hk := s.kinetic_scale
  have hv := (s.C (10^50)).mul (s.population.div c.tilt.sqrt)
  have hp := (((s.C (10^50)).mul ht).add (hv.mul ht.sqrt)).mul s.population
  have hq := (s.C (8*10^50)).mul ((s.log_base.pow 5).sqrt.mul hk)
  have hr := (((s.C 8).mul hv).mul hk).mul ((s.C 4).div ht.sqrt)
  exact ((hp.add hq).add hr).adapt

theorem center_loss :
    Loss s (Juniper.center 𝜈 𝛋 𝛅 𝑱₁ θ 𝑨 𝒕 𝒔) (-180) := by
  have hd := c.tilt
  have hk := s.kinetic_scale
  have h := (hd.sqrt.mul (hk.div s.cap.sqrt)).add ((hk.mul s.population).div s.cap)
  have h' := (s.collar.sqrt.mul (hk.div (hd.pow 2).sqrt)).add
    ((hk.mul s.population).div (hd.pow 2))
  have hp := ((s.C 32000).mul h').add ((s.C 36).mul (hk.div (s.collar.pow 2).sqrt))
  have hf := (s.C 100).mul ((s.leak.add ((s.C 32000).mul h)).add hp)
  have hh := (s.C 16000000).mul (c.annulus.div (s.radial.div (s.C 8)).sqrt)
  have he := (s.C 8000000).mul (((s.C 36).mul (hk.div hd.sqrt)).add ((s.C 4000).mul h))
  have ht := ((s.C 3).mul s.leak).add ((s.C 96000).mul h)
  have hu := (s.C 16).mul (ht.add ((s.C 36).mul (hk.div s.radial.sqrt)))
  exact (((s.C 24).mul (hf.add (hh.add he))).add hu).adapt

theorem center_error : 𝒩 ≤ 𝑷 := by
  have hk := s.kinetic_scale
  have ht := hk.div s.target.sqrt
  have hp := ((s.C 16).mul s.cross_loss).add ((s.C 2).mul c.center_loss)
  have he := hp.add ((s.C (16*36)).mul (ht.add (hk.div s.radial.sqrt)))
  have hg := ((s.C (1024*10*10)).mul s.motion).div ((s.C 3).mul s.cross)
  have hm := (s.C 16).mul (((s.C 36).mul ht).add (((s.C 4).mul hg).mul s.population))
  exact (he.add hm).le s.allowance

theorem total_error {n : ℕ} (hn : n ≤ 𝑱) :
    (𝒩+4*n*𝑭₁)*𝑽 ≤ 𝒆*𝑹 := by
  have he := add_le_add c.center_error (s.all_rows hn)
  exact (mul_le_mul_of_nonneg_right he s.volume_bound.pos.le).trans
    (((s.allowance.add s.allowance).mul s.volume_bound).le (s.tolerance.mul s.total))

end Choice

end Ruler
end Moat
