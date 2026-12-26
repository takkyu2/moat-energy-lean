module

public import Moat.FurrowPaired
public import Moat.FurrowAxial
public import Moat.ReceiverScore
public import Moat.AegisSupply

/-! # Two clipped legs as a single two-particle measurement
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

open Moat.Mirror Moat.Axial Moat.Receiver
variable {I H : Type} [Fintype I] [Fintype H] [Nonempty I]
    {a c g₀ r h K Y₀ β₀ : ℝ} {ψ : Wave (Site L)} {Q : Bool → H → Site L → ℝ}
    {f₀ : Site L → ℝ} {i j l i₀ j₀ l₀ : I} {h₀ : 0 < g₀} {hc : 0 < c}
local notation "𝑉" => volume L
local notation "𝒮" => Spectral.edges L (16*z.δ^2) z.h₀
local notation "𝑪" => Axial.clip W (z.θ/32) z.h₀
local notation "𝖊" => shield W z β
local notation "𝔘" => Aegis.front z.d r t i i₀ j l j₀ l₀ (Axial.clip W (z.θ/32) z.h₀)
    (shield W z β) Q f₀ (Spectral.edges L (16*z.δ^2) z.h₀) h₀ hc
local notation "𝔙" => Aegis.rear z.d r t i i₀ j l j₀ l₀ (Axial.clip W (z.θ/32) z.h₀)
    (shield W z β) Q f₀ (Spectral.edges L (16*z.δ^2) z.h₀) h₀ hc
local notation "𝔕" => Sill.give r i₀ (probe W z)
    (Aegis.rear z.d r t i i₀ j l j₀ l₀ (Axial.clip W (z.θ/32) z.h₀)
    (shield W z β) Q f₀ (Spectral.edges L (16*z.δ^2) z.h₀) h₀ hc)

local notation "𝜇" => Tray.distribution (Cloud.part L z.u) 8
local notation "𝑯" => Tariff.low (2*z.α) z.B z.w
local notation "𝑸" => Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8)
    (Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2))
local notation "𝝌" => Vane.window (Cloud.part L z.u) 8 Z (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s))
local notation "𝝃" => Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ)
local notation "𝒈" => (fun k : Site L => Tariff.band k * Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2) k)

def applyRadial {J : Type} (u : Site L → ℝ) (F : Bool → J → Site L → ℝ) :=
  fun o j k => u k * F o j k

def pairedMask (z : Size) (W Y Z : Finset (Site L)) :=
  couple (applyRadial (Vane.radial (Cloud.part L z.u) 8 (2*z.σ)) (Axial.mask W Y (z.θ/32) z.t))
    (applyRadial (ratio (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2))
      (Sill.send (2*z.α) Z (Aperture.disk L z.p) (expand Y z.t (broad (Cloud.part L z.u) 8 (3*z.α)))))

theorem slice_eq (hs : Mesh L z) (p : Frames z v R W Y Z) :
    pairedMask z W Y Z =
    couple (groups 𝑪 + probe W z) (Sill.send (2*z.α) Z 𝒴 𝑭) := by
  exact congrArg₂ couple (funext fun o => funext fun j => funext fun k =>
    (axial_slice hs p o j k).symm) (funext fun _ => funext fun _ => funext fun _ => slice hs p)

theorem axial_end (hs : Mesh L z) (p : Frames z v R W Y Z) (o : Bool) :
    Receiver.inside z.t ((groups 𝑪 + probe W z) o) := by
  intro j k hk
  rw [axial_slice hs p,Axial.inside p.radial W _ o j k hk,mul_zero]

theorem arc_end (hs : Mesh L z) (p : Frames z v R W Y Z) (o : Bool) :
    Receiver.inside z.t (Sill.send (2*z.α) Z 𝒴 𝑭 o) := by
  intro j k hk
  rw [←slice hs p,Sill.send,expand_zero p.radial _ hk,mul_zero,zero_mul,mul_zero]

end Furrow
end Moat
