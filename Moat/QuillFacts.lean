module

public import Moat.QuillMesh

/-! # Elementary consequences of the mesh inequalities
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Quill

open Moat.Chords Moat.Shear Moat.Compass Moat.Vane Moat.Spectral
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]
    {Z : Finset (Site L)} {a b c h r D : ℝ} {k p q v : Site L}
local notation "𝑉" => volume L

variable {z : Size} {f : Site L → ℝ} {o : Bool}
local notation "𝒳" => Cloud.part L z.u
local notation "𝒴" => Aperture.disk L z.p
local notation "𝒲" => Aperture.disk L (z.p+16*z.s)
local notation "𝜇" => Tray.distribution (Cloud.part L z.u) 8
local notation "𝑯" => Tariff.low (2*z.α) z.B z.w
local notation "𝑸" => Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8) f
local notation "𝝌" => Vane.window (Cloud.part L z.u) 8 Z (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s))
local notation "𝝃" => Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ)
local notation "𝒮" => Spectral.edges L (16*z.δ^2) z.h₀

namespace Mesh

variable (s : Mesh L z)
include s

theorem ready : 0 < ((𝒳).card:ℝ) := Tray.part_pos s.move (by linarith only [s.top])
theorem small : ∀ v ∈ 𝒳, gap v 0 ≤ z.u := Vane.inside s.move s.top

theorem grid₀ : Compass.Grid L z.α z.gapLimit z.totalWidth z.ρ z.σ := by
  have h := s.grid
  refine ⟨h.angle,h.radius,h.small,?_,h.mesh,h.tip,h.narrow,h.unit,h.drift,h.residual⟩
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by have := Atlas.step_pos L;positivity)) (by norm_num : (0:ℝ) ≤ 8)).trans h.jump

theorem w_le : z.w ≤ z.B*z.w := le_mul_of_one_le_left s.width.le s.band
theorem wide : z.σ ≤ z.wide := by
  unfold Size.wide
  linarith only [s.inner,s.w_le,s.width]

theorem fine : 1 ≤ z.w*L := s.large.trans (mul_le_mul_of_nonneg_right s.inner (Nat.cast_nonneg _))
theorem enough : 1 ≤ z.wide*L :=
  s.large.trans (mul_le_mul_of_nonneg_right s.wide (Nat.cast_nonneg _))
theorem small_tip : 20*z.δ < 2*z.α := by
  have hh := s.high
  norm_num at hh
  linarith only [hh,s.margin,s.grid.narrow,s.grid.angle,s.move]

theorem broad : z.B*z.w+8*(8:ℕ)*Atlas.step L ≤ z.wide := by
  unfold Size.wide
  have hh := s.path
  norm_num at hh ⊢
  linarith only [hh,s.inner,s.w_le,Atlas.step_pos L]

theorem factor : 2*(Atlas.step L/z.d) ≤ z.wide := by
  unfold Size.wide
  linarith only [s.short,s.inner,s.w_le]

theorem log_bound : z.e*log (1/z.w) ≤ 1 := by
  have hw := s.width
  exact (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
    (one_div_le_one_div_of_le s.narrow s.inner)) s.positive).trans s.logs

end Mesh

end Quill
end Moat
