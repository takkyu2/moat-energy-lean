module

public import Moat.WrenShift
public import Moat.WrenChange
public import Moat.WrenBack

/-! # Reconstruction of the shifted trimer coefficient on the full transverse band
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Wren
open Moat.Chords Moat.Shear Moat.Spectral Moat.EdgeMask Moat.Axial Moat.Aperture
open Moat.Receiver Moat.Flux Moat.Lagoon
variable {L n : ℕ} [NeZero L] {H : Type} [Fintype H]
    {k v P ζ : Site L} {o : Bool}
    {r d a A B C δ θ α ε t w s p u b R : ℝ} {Z Y W X : Finset (Site L)}
    {f g m μ : Site L → ℝ} {U : Bool → Site L → ℝ}
    {F : Bool → Label L → Site L → ℝ} {G Q : Bool → H → Site L → ℝ}
local notation "𝒴" => disk L p
local notation "𝒲" => disk L (p+16*s)
local notation "𝚫" => (2*(n:ℝ)*u)

open Quill
variable {z : Size} {η ρ Δ H₀ : ℝ}
local notation "𝒳" => Cloud.part L z.u
local notation "𝒜" => Aperture.disk L z.p
local notation "𝒞" => Aperture.disk L (z.p+16*z.s)
local notation "𝑭" => Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2)
local notation "𝑮" => Vane.broad (Cloud.part L z.u) 8 (3*z.α)
local notation "𝜇" => Tray.distribution (Cloud.part L z.u) 8
local notation "𝑯" => Tariff.low (2*z.α) z.B z.w
local notation "𝑬" => EdgeMask.expand Y z.t (Vane.broad (Cloud.part L z.u) 8 (3*z.α))
local notation "𝑺" => Sill.send (2*z.α) Z (Aperture.disk L z.p)
    (EdgeMask.expand Y z.t (Vane.broad (Cloud.part L z.u) 8 (3*z.α)))
local notation "𝑷" => Axial.mask W Y (z.θ/32) z.t
local notation "𝑸" => Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8)
    (Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2))
local notation "𝒛" => Sill.rest 𝜇 Tariff.band 𝑯

local notation "𝑨" => (1+z.ε)
local notation "𝑭₁" => Patchwork.couple 𝑷 𝑺
local notation "𝑳" => Patchwork.lift (2*z.α) (Furrow.constant z W) 𝑭₁
local notation "𝕎" => Tray.run 𝒳 (Receiver.fold 𝑳) 8
local notation "𝔽" => Receiver.byAxis (Label L) 𝑸
local notation "𝑩" => Patchwork.budget (2*z.α) Conduit.frameBudget
local notation "𝑫" => ((𝑩/z.t)^2*(4*(z.B*z.w))^2)

variable (z) in
def shiftPrice := 𝑫

variable (z W Y Z) in
def send := 𝕎
variable (L z) in
def receive := 𝔽
def weights (W Y Z : Finset (Site L)) (z : Size) :=
  collapse (Wren.send (W:=W) (Y:=Y) (Z:=Z) (z:=z)) (Wren.receive L z)

variable (hs : Mesh L z) (hf : Furrow.Frames z r R W Y Z)
    (ht : Mica.Tune L z η ρ Δ H₀)
include hs hf ht

theorem perturbed (hv : Outer z v) (hζ : height ζ ≤ z.w)
    (hj : jac o ζ ≤ z.θ/32) :
    (𝒛 o v-2*Lagoon.value (weights W Y Z z) W ζ v o)^2 ≤ shiftPrice z*(128/z.α) := by
  have ha := hs.grid.angle
  have hq : ∀ j, ∑ i, 𝔽 j i v^2 ≤ 32*(1/z.α) := fun j =>
    back hs ht hf hv (by positivity) (fun b => by
      rw [one_div,le_inv_mul_iff₀ ha,mul_one]; linarith only [ha,hv.1 b]) j.1
  have he := change hf.axial (by positivity) (drift hs hf hv hζ) hq o
  rw [←point hs hf hv hζ hj,←mul_sub,mul_pow,direct,weights,send,receive,shiftPrice]
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2^2)).trans_eq ?_
  ring

theorem value (hv : Outer z v) (hζ : height ζ ≤ z.w)
    (hj : jac o ζ ≤ z.θ/32)
    (he : 0 ≤ ε) (hb : shiftPrice z*(128/z.α) ≤ ε^2) :
    |2*Lagoon.value (weights W Y Z z) W ζ v o-target z.w o v| ≤ ε+η := by
  apply (abs_sub_le _ (𝒛 o v) _).trans
  rw [abs_sub_comm _ (𝒛 o v)]
  exact add_le_add ((sq_le_sq.mp ((perturbed hs hf ht hv hζ hj).trans hb)).trans_eq
    (abs_of_nonneg he)) (response hs ht hv o)

end Wren
end Moat
