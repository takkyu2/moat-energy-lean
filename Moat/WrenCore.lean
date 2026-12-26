module

public import Moat.WrenPair

/-! # Reduction of the unextended pair to its normal response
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

def Outer (z : Size) (v : Site L) := Fiber.Far (8*z.α) (z.B/4) z.w v

variable (hs : Mesh L z) (hf : Furrow.Frames z r R W Y Z)
include hs

theorem outer (hv : Outer z v) : Fiber.Far (2*z.α) z.B z.w v :=
  ⟨fun o => by linarith only [hs.grid.angle,hv.1 o],by
    linarith only [hv.2,hs.w_le,hs.width]⟩

omit [NeZero L] in
theorem margin (hv : Outer z v) :
    ∀ o, 2*(3*z.α)+2*(8:ℕ)*z.u ≤ jac o v := by
  intro o
  linarith only [hv.1 o,hs.high,hs.concentration,hs.margin,hs.grid.narrow,hs.grid.angle]

include hf

theorem fixed (hv : Outer z v) : 𝑭 v = 1 := by
  have ha := hs.grid.angle
  have he := mul_le_mul_of_nonneg_right hf.band hs.width.le
  exact Vane.core hs.ready hs.small (by positivity)
    ((add_le_add hv.2 (hs.shift.trans hs.inner)).trans (by rw [div_mul_eq_mul_div];linarith only [he])) (margin hs hv)

theorem point (hv : Outer z v) (hζ : height ζ ≤ z.w) (hj : jac o ζ ≤ z.θ/32) :
    2*direct W 𝑷 𝑺 𝑸 ζ v o = 𝒛 o v := by
  have ht := hs.tip
  have ha := hs.grid.angle
  have hθ : 0 < z.θ/32 := by positivity
  have hm : 𝑬 (-v) = 1 := by
    rw [EdgeMask.expand,broad hs.ready hs.small (by positivity) (margin hs hv),
      EdgeMask.inner hf.radial (by rw [Offset.height_neg]; exact (outer hs hv).2.trans hf.width),
      one_mul]
  have hv' : 2*(z.θ/32) ≤ jac o v := by
    linarith only [hs.margin,hs.grid.narrow,ha,hv.1 o]
  have he : 2*(8:ℕ)*z.u ≤ 4*z.s := by
    linarith only [hs.shift,hs.inner,hs.w_le,hf.width,hf.second,hs.width]
  rw [pairing hf.axial (angle hf.radial hθ (hζ.trans (hs.w_le.trans hf.width)) hj)
    (inactive hθ hv')]
  exact reflected (by positivity) hs.ready hs.small hf.receiver he hm (fixed hs hf hv)
    𝜇 Tariff.band 𝑯 o

end Wren
end Moat
