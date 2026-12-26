module

public import Moat.RulerSelect
public import Moat.FurrowFrame

/-! # A common overlap window for the two frames and the cardinality bound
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

local notation "𝛈" => y^(-50000000:ℤ)
local notation "𝛒" => y^(-600000000:ℤ)
local notation "𝚫" => y^(-610000000:ℤ)
local notation "𝑯" => y^(11000000:ℤ)
local notation "𝑹" => (x^800*y^(1000000090:ℤ))
local notation "𝛋" => y^(100:ℤ)
local notation "𝒀" => pieces L (𝒔/16)
local notation "𝑩" => y^(100:ℤ)
namespace Base
variable (s : Base L x y)
include s

theorem radius_bound : Exact s 𝑹 0 800 1000000090 := s.monomial _ _
theorem ratio : Exact s 𝑩 0 0 100 := s.power _
theorem frame [NeZero L] : Pane.Frame 𝒔 𝒁 :=
  Pane.frame s.radial.pos (s.radial.le (s.unit.div (s.C 20)))
    (s.unit.le (s.radial.mul s.box_bound))
theorem radial_frame [NeZero L] : Pane.Frame (𝒔/16) 𝒀 := by
  have h := s.radial.div (s.C 16)
  exact Pane.frame h.pos (h.le (s.unit.div (s.C 20))) (s.unit.le (h.mul s.box_bound))

end Base

namespace Choice
variable [NeZero L] {s : Base L x y} (c : Choice s θ p)
include c

theorem frames (hw : Plateau.Window 𝒔 p 𝒆 𝒁) :
    Furrow.Frames 𝒛 𝒗 𝑹 (pieces L 𝒗) 𝒀 𝒁 := by
  have h := Pane.frame c.span.pos (c.span.le (s.unit.div (s.C 20)))
    (s.unit.le (c.span.mul s.box_bound))
  exact ⟨h,s.radial_frame,hw,(s.C 4).le s.extent,
    (s.extent.mul s.width).le (s.radial.div (s.C 4)),
    s.radial.le (c.angle.div (s.C 32)),s.radial.le c.span,le_rfl,
    ((s.C 14).mul c.span).le s.radius_bound,((s.C 2).mul c.span).le s.radius_bound⟩

theorem card : ((Aperture.disk L 𝒗).card:ℝ) ≤ 𝑩*(𝒁).card := by
  have hh : 𝒔^2*𝑽/1024 ≤ ((𝒁).card:ℝ) :=
    (Cloud.part_bound s.radial.pos (s.radial.le (s.unit.div (s.C 20)))).1.trans
      (Nat.cast_le.mpr (card_le_card subset_union_left))
  exact (Aperture.disk_card c.span.pos (c.span.le (s.unit.div (s.C 2)))
    (s.unit.le (c.span.mul s.box_bound))).trans
    ((((s.C 36).mul (c.span.pow 2)).mul s.volume_bound).le
      (s.ratio.mul (((s.radial.pow 2).mul s.volume_bound).div (s.C 1024))) |>.trans
        (mul_le_mul_of_nonneg_left hh s.ratio.pos.le))

end Choice

end Ruler
end Moat
