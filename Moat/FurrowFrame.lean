module

public import Moat.FurrowWidth
public import Moat.FurrowSmooth
public import Moat.AxialEnds

/-! # Matching broad frames at the axial and transverse ends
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

open Moat.Patchwork
variable {v R : ℝ}
local notation "𝑬" => expand Y z.t (broad (Cloud.part L z.u) 8 (3*z.α))
local notation "𝑺" => Sill.send (2*z.α) Z (Aperture.disk L z.p)
    (expand Y z.t (broad (Cloud.part L z.u) 8 (3*z.α)))
local notation "𝑷" => Axial.mask W Y (z.θ/32) z.t
local notation "𝑨" => (1+z.ε)

structure Frames (z : Size) (v R : ℝ) (W Y Z : Finset (Site L)) : Prop where
  axial : Pane.Frame v W
  radial : Pane.Frame (z.t/16) Y
  receiver : Plateau.Window z.s z.p z.ε Z
  band : 4 ≤ z.B
  width : z.B*z.w ≤ z.t/4
  cap : z.t ≤ z.θ/32
  first : z.t ≤ v
  second : z.t ≤ z.s
  size₁ : 14*v ≤ R
  size₂ : 2*(z.p+16*z.s) ≤ R

variable (h : Mesh L z) (p : Frames z v R W Y Z)
include h p

theorem extended : Jet.Smooth z.t expense (fun _ => True) 𝑬 := by
  have ht : 0 < z.t := by linarith only [p.radial.1]
  exact expand_regular p.radial (broad_smooth h.ready ht
    (by linarith only [p.cap,h.margin,h.grid.narrow,h.tip]) 8)

theorem outside {j : Site L} (hk : 𝑺 o j k ≠ 0) : ∀ b, 2*z.α ≤ jac b k :=
  spaced h (left_ne_zero_of_mul (Sill.live hk).1)

theorem paired_ends : Ends (2*z.α) (z.θ/4) 𝑨 𝑷 𝑺 := by
  have hα := h.grid.angle
  refine ⟨by positivity,by linarith only [h.margin,h.grid.unit],?_,fun _ _ _ hk =>
    outside h p hk,Axial.first_sq p.axial Y (z.θ/32) z.t,?_⟩
  · intro o j k hk
    exact axial p.radial (by linarith only [h.tip] : (0:ℝ) < z.θ/32)
      (by linarith only [h.margin,h.grid.narrow,h.tip]) (by linarith only [h.tip])
      (by linarith only [p.cap,h.tip]) (by linarith only [h.margin,h.grid.unit])
      (left_ne_zero_of_mul hk)
  exact Sill.send_sq p.receiver (by positivity) h.eps h.back
    (expand_unit _ _ (broad_unit 𝒳 8 (3*z.α))) (fun _ hk => spaced h (left_ne_zero_of_mul hk))

theorem widen : Patchwork.Packet z.t R (Sill.amp expense 𝒴)
    (2*(𝒴).card) (Sill.envelope expense) (𝑺 o) :=
  Sill.send_packet p.receiver (by have := h.grid.angle;positivity) h.angle
    (by linarith only [p.radial.1]) p.second p.size₂
    (expand_unit _ _ (broad_unit 𝒳 8 (3*z.α))) expense_pos (extended h p) o

theorem slice {j : Site L} :
    𝜑 k * 𝑺 o j k = Sill.send (2*z.α) Z 𝒴 𝑭 o j k := by
  have he : 𝜑 k * 𝑬 k = 𝑭 k := by
    by_cases hk : 𝜑 k = 0
    · simpa only [hk,mul_zero,zero_mul,expand] using
        recover 𝒳 8 (3*z.α) (z.B*z.w/2) k
    rw [expand,inner p.radial ((capped h p.band hk).trans p.width),mul_one]
    exact recover ..
  rw [Sill.send,Sill.send,←he]
  ring

end Furrow
end Moat
