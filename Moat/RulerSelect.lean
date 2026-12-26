module

public import Moat.RulerCount
public import Moat.Thicket
public import Moat.PlateauWindow

/-! # Choosing the dyadic endpoint and the overlap shell simultaneously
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

structure Choice (s : Base L x y) (θ p : ℝ) : Prop where
  tilt : Range s θ 0 400 (-1000) (-999)
  radius : Range s p 0 800 1000000016 1000000020

namespace Base
variable (s : Base L x y)
include s

theorem select [NeZero L] (hl : -log x ≤ y^2) :
    ∃ n ≤ ⌈y^4⌉₊, ∃ θ p : ℝ, Choice s θ p ∧ Thicket.Grid θ (3*𝛂) n ∧
      Plateau.Window 𝒔 p 𝒆 𝒁 := by
  have hd := (s.C 8).mul s.aperture
  have ha := (s.C 3).mul s.cross
  obtain ⟨n,hn,θ,hθ,hθ',hgrid⟩ := Thicket.grid s.aperture.pos (hd.le ha)
    (ha.le (s.unit.div (s.C 32))) (s.steps hl hd.pos ((ha.mul (s.axis.pow 2000)).le hd))
  have hc := s.ceiling 16
  have hc' : 1 ≤ ⌈y^16⌉₊ := by exact_mod_cast s.unit.le hc
  have hrad : Range s (Plateau.shellRadius 𝒔 ⌈y^16⌉₊) 0 800 1000000016 1000000018 :=
    ((s.C 16).mul hc).mul s.radial
  obtain ⟨p,hp,hp',hwin⟩ := Plateau.window L hc'
    ((s.C 150000).le (hc.mul s.tolerance)) s.eps s.eps_le s.radial.pos
    (hrad.le (s.unit.div (s.C 20))) (s.unit.le (s.radial.mul s.box_bound))
  refine ⟨n,hn,θ,p,⟨s.aperture.weaken hθ hθ' ((s.C 4).mul s.aperture),?_⟩,hgrid,hwin⟩
  have hs := ((s.C 16).mul s.radial).pos
  exact (hrad.weaken hp ((le_add_of_nonneg_right hs.le).trans hp') ((s.C 2).mul hrad)).adapt

end Base

namespace Choice
variable {s : Base L x y} (c : Choice s θ p)
include c
theorem span : Range s 𝒗 0 800 1000000016 1000000021 :=
  (c.radius.add ((s.C 16).mul s.radial)).adapt

theorem angle : Range s (𝒛).θ 0 400 (-1000) (-998) :=
  (s.C 32).mul c.tilt
end Choice

theorem reduce_angle (L : ℕ) (x y θ p : ℝ) : (sizes L x y θ p).θ / 32 = θ := by
  change 32*θ/32 = θ
  ring

end Ruler
end Moat
