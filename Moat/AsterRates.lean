module

public import Moat.AsterCharge

/-! # Uniform charge in the physical box up to the growing displacement radius
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aster
open Moat.Ruler
open Moat.Quill Moat.Chords Moat.Spectral Moat.Cloud Moat.Pane Moat.Aperture
open Moat.Receiver Moat.Escort Moat.Mirror
variable {L N : ℕ} [NeZero L] {x y : ℝ}
variable {s : Base L x y} {θ p : ℝ} {n : ℕ}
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
local notation "𝑰" => Fin 9
local notation "𝑭" => Mirror.fee 𝑰 𝒓
local notation "𝒕₁" => (y^(-300000:ℤ))
local notation "𝛅" => (x^1601+x^4000/𝒕^2)
local notation "𝒇" => (64/(𝒖*L))
local notation "𝒉" => (y^(-50000000000:ℤ))
local notation "𝒃₀" => (𝒘*y^(10:ℤ))

local notation "𝒗₁" => pieces L 𝒗
local notation "𝑪" => Axial.clip 𝒗₁ θ 𝒕
local notation "𝒮" => edges L (16*(x^404)^2) (x^1198)
local notation "𝑲" => Site L
local notation "𝑯" => Aegis.main 𝑰 𝒓 𝒮
local notation "𝑩₀" => (𝒃*𝒘)
local notation "𝑬" => (𝒆*𝑹)
local notation "𝜈₀" => (y^(-40:ℤ))
variable {ψ : Wave (Site L)} {W : Finset (Site L)} {b d t a D τ δ : ℝ}
    {o : Bool} {z : Site L}
local notation "𝑻" => take 𝒮 𝒗₁ b θ o z
local notation "𝑰₀" => error 𝒮 𝒗₁ b θ 𝒕 o z
set_option maxHeartbeats 1200000

theorem area_cost (c : Choice s θ p) :
    (∑ j, area (𝑪 j)) ≤ (288*θ*𝒕)*𝑽 := by
  rw [Basil.clip_area (Onyx.frame c) c.tilt.pos
    (((s.C 2).mul c.tilt).le (s.unit.div (s.C 4))) (s.cap.le (s.unit.div (s.C 4)))]
  exact Axial.area_core c.tilt.pos (((s.C 2).mul c.tilt).le (s.unit.div (s.C 4)))
    s.cap.pos (s.cap.le (c.tilt.pow 2)) (s.unit.le (s.cap.mul s.box_bound))

omit [NeZero L] in
theorem defect_cost (c : Choice s θ p) (hb : 𝒘 ≤ b) :
    defect (x^404) b 𝑩₀ 𝒗 ≤ 𝜈₀ := by
  have h₁ : 0 < 𝒘 := s.width.pos
  have h₂ := h₁.trans_le hb
  have h₃ : 100*(x^404)^2/b ≤ 100*(x^404)^2/𝒘 :=
    div_le_div_of_nonneg_left (by positivity) h₁ hb
  have h₄ := ((s.C 100).mul ((s.axis.pow 404).pow 2)).div s.width
  have h₅ := ((s.C (10^10)).mul (s.extent.mul s.width)).div c.span
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₃ 2)
      (by norm_num : (0:ℝ) ≤ 2)) le_rfl).trans
      ((((s.C 2).mul (h₄.pow 2)).add ((s.C 16).mul h₅)).le (s.power (-40)))

theorem full_cost (c : Choice s θ p) (q : Particles s N) (hψ : State .hard N ψ) :
    Sedge.charge 𝒓 ψ 𝑻 ≤ 5*𝑹 := by
  have hs : ((𝒮).card:ℝ) ≤ x^1601*𝑽 := Facet.tips_card s.xpos s.tiny s.sub
  have h₁ := full s.stretch hψ (Onyx.frame c) 𝒮 b θ o z
  have h₂ := (mul_le_mul_of_nonneg_left hs ((s.C 3).mul s.mirror).pos.le).trans
    ((((s.C 3).mul s.mirror).mul ((s.axis.pow 1601).mul s.volume_bound)).le s.total)
  linarith only [h₁,h₂,q.above]

theorem cost (c : Choice s θ p) (hb : 𝒘 ≤ b) (q : Particles s N)
    (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽) (hz : gap z 0 ≤ 𝑩₀) :
    Sedge.charge 𝒓 ψ 𝑰₀ ≤ 𝑬 := by
  have h₁ := compare s.stretch hψ (Onyx.frame c) (s.width.pos.trans_le hb) c.tilt.pos
    (c.tilt.le (s.unit.div (s.C 8))) s.cap.pos (s.axis.pow 404).pos.le
    (((s.C 40).mul (s.axis.pow 404)).le c.tilt)
    ((s.axis.pow 1198).le ((s.axis.pow 404).pow 2)) hz
    ((s.extent.mul s.width).le (c.tilt.div (s.C 8))) o
  have hs : ((𝒮).card:ℝ) ≤ x^1601*𝑽 := Facet.tips_card s.xpos s.tiny s.sub
  have hd : occ ψ (univ \ 𝒮) ≤ x^1601*𝑽 := Facet.depleted hψ s.xpos s.tiny s.sub q.high_count he
  have hm := (s.axis.pow 1601).mul s.volume_bound
  have hu := ((s.C 3).mul s.mirror).mul
    (((s.C 2).mul hm).add ((s.C 2).mul (c.caps_mass.mul s.volume_bound)))
  have hv := (s.C 2).mul ((((s.power (-40)).mul q.number).add ((s.C 4).mul hm)).add
      ((s.C 4).mul (s.ceiling_energy.div (s.cap.pow 2))))
  refine h₁.trans (le_trans ?_ ((hu.add hv).le (s.tolerance.mul s.total)))
  gcongr
  · exact ((s.C 3).mul s.mirror).pos.le
  · exact area_cost c
  · exact defect_cost c hb

end Aster
end Moat
