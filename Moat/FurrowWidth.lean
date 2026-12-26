module

public import Moat.FurrowRadii

/-! # Plateau radii and support at the direct and return scales
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Furrow

open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.EdgeMask Moat.Vane Moat.Quill
variable {L : ℕ} [NeZero L] {Z Y W X : Finset (Site L)}
    {α θ T β ε b t D d u s A : ℝ} {f m : Site L → ℝ} {n : ℕ}
    {k q : Site L} {o : Bool} {z : Size}
local notation "𝚫" => (2*(n:ℝ)*u)

local notation "𝒳" => Cloud.part L z.u
local notation "𝒴" => Aperture.disk L z.p
local notation "𝒲" => Aperture.disk L (z.p+16*z.s)
local notation "𝑭" => Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2)
local notation "𝑮" => broad (Cloud.part L z.u) 8 (3*z.α)
local notation "𝜑" => ratio (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2)
local notation "𝜆" => Vane.radial (Cloud.part L z.u) 8 (2*z.σ)

theorem wide_live (ht : ∀ x ∈ X, gap x 0 ≤ u) (hα : 0 < α)
    (hk : broad X n α k ≠ 0) : ∀ o, α-𝚫 ≤ jac o k := by
  obtain ⟨l,hl,he⟩ := level_at ht hk
  intro o
  linarith only [remote_live hα he o,hl,(perturb o k l).1]

variable (h : Mesh L z)
include h

theorem spare : 2*(8:ℕ)*z.u ≤ z.α := by
  have he := h.high
  linarith only [he,h.concentration,h.margin,h.grid.narrow]

theorem ready : Tray.Soft z.d 1 8 𝑭 :=
  far_soft h.move (by linarith only [h.top]) h.step h.smooth _ _ _

theorem spaced (hk : 𝑮 k ≠ 0) : ∀ o, 2*z.α ≤ jac o k := by
  intro o
  have hα := h.grid.angle
  have ha := wide_live h.small (by positivity) hk o
  linarith only [ha,spare h]

theorem room (hb : 4 ≤ z.B) : 2*(8:ℕ)*z.u ≤ z.B*z.w/4 := by
  refine (h.shift.trans h.inner).trans ((le_div_iff₀ (by norm_num)).mpr ?_)
  rw [mul_comm z.w]
  exact mul_le_mul_of_nonneg_right hb h.width.le

theorem remote_support (hb : 4 ≤ z.B) : Tariff.Supported (2*z.α) z.B z.w 𝑭 :=
  Vane.supported h.small (by have := h.grid.angle;positivity)
    (by linarith only [spare h]) (by linarith only [room h hb,h.w_le,h.width])

theorem full (hb : 4 ≤ z.B) (hk : height k ≤ z.B*z.w/4)
    (ha : ∀ o, 7*z.α ≤ jac o k) : 𝑭 k = 1 :=
  Vane.core h.ready h.small (by have := h.grid.angle;positivity)
    (by linarith only [hk,room h hb]) (fun o => by linarith only [ha o,spare h])

theorem bulk (hb : 4 ≤ z.B) (hk : height k ≤ z.B*z.w/4) : 𝜑 k = 1 :=
  ratio_one h.small h.move.le (by linarith only [hk,room h hb]) _

theorem capped (hb : 4 ≤ z.B) (hk : 𝜑 k ≠ 0) : height k ≤ z.B*z.w := by
  linarith only [ratio_live h.small h.move.le hk,room h hb,h.width,h.w_le]

end Furrow
end Moat
