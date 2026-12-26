module

public import Moat.FurrowFrame
public import Moat.ConduitPrice

/-! # Full extension data with explicit slope of the two frames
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

def constant (z : Size) (W : Finset (Site L)) :=
  slope z.t (Axial.amp W) (Sill.amp expense (Aperture.disk L z.p))

variable (h : Mesh L z) (p : Frames z v R W Y Z)
include p

theorem source (o : Bool) :
    Packet z.t R (Axial.amp W) (Axial.count W) Conduit.frameBudget (𝑷 o) :=
  Conduit.budget (Axial.grid p.axial p.radial p.cap p.first p.size₁ o)
    (le_max_left _ _)

include h

theorem distal (o : Bool) : Packet z.t R (Sill.amp expense 𝒴)
    (2*(𝒴).card) Conduit.frameBudget (𝑺 o) :=
  Conduit.budget (widen h p) (le_max_right _ _)

theorem data : Data (2*z.α) (z.θ/4) 𝑨 (constant z W) z.t (couple 𝑷 𝑺) :=
  paired (source p) (distal h p) (paired_ends h p)

end Furrow
end Moat
