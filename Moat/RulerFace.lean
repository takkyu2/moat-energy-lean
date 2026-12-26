module

public import Moat.RulerRow
public import Moat.JuniperWitness

/-! # The cap boundary, leakage and cross terms all save powers of the logarithm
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
abbrev Loss (s : Base L x y) (q : ℝ) (u : ℤ) :=
  Band s q (key 0 4000 0) (key 0 1600 u)

namespace Base
variable (s : Base L x y)
include s

theorem leak : Loss s (Juniper.leakage 𝜈 𝛅) (-390) :=
  (s.tip_loss.mul ((s.C 5).mul (s.population.pow 2))).sqrt.adapt

theorem contact : Loss s (Juniper.contact 𝜈 𝛅 𝑨 𝒕) (-95) := by
  have h := (((s.C 96).mul s.collar).mul s.cap).add (s.population.pow 2)
  exact (s.tip_loss.mul h).sqrt.adapt

theorem edge : Loss s (Juniper.radial 𝜈 𝛋 𝑨 𝒕) (-95) := by
  have h := s.kinetic_scale
  exact ((s.collar.sqrt.mul (h.div s.cap.sqrt)).add
    ((h.mul s.population).div s.cap)).adapt

theorem face : Loss s (Juniper.face 𝜈 𝛋 𝑱₁ 𝑨 𝒕) (-90) := by
  have hd := s.collar
  have he := hd.pow 2
  have ht := s.cap
  have hv := s.population
  have hz := (ht.div he).add ((hd.sqrt.mul hv).div he)
  have hp := (((s.C 40000000000000000).mul ht.sqrt).mul hz).mul hv
  have hu := (((s.C 4).mul hd.sqrt).div ht.sqrt).add
    (((s.C 600000000).mul (s.log_base.pow 5)).div hd)
  have hf := ((s.C 12).div hd).add (hu.mul (hv.div he))
  exact (hp.add (((s.C 320000000000000000).mul hf).mul s.kinetic_scale)).adapt

theorem cross_loss : Loss s (Juniper.cross 𝜈 𝛋 𝛅 𝑱₁ 𝑨 𝒕) (-85) := by
  have h := (s.C 36).mul (s.kinetic_scale.div (s.collar.pow 2).sqrt)
  have hu := (s.face.add h).add ((s.C 4000).mul s.edge)
  exact (hu.add ((s.C 2).mul s.contact)).adapt

end Base

end Ruler
end Moat
