module

public import Moat.MicaPrice

/-! # Concrete widths for uniform integral comparison on the transverse arcs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mica

open Moat.Chords Moat.Shear Moat.Spectral Moat.Quill
variable {L : ℕ} [NeZero L] {z : Size} {η ρ δ H a : ℝ}
    {f : Site L → ℝ}
local notation "𝑉" => volume L
local notation "𝒳" => Cloud.part L z.u
local notation "𝜇" => Tray.distribution (Cloud.part L z.u) 8
local notation "𝑯" => Tariff.low (2*z.α) z.B z.w

structure Tune (L : ℕ) (z : Size) (η ρ δ H : ℝ) : Prop where
  mesh : Fiber.Mesh L z.α (z.B+1) z.w ρ
  shift : Tariff.Shift (2*z.α) δ ρ
  range : 2*(8:ℕ)*z.u ≤ δ*z.w
  envelope : 16 ≤ H
  tol : H*ρ ≤ 1
  resolution : 2 ≤ H*z.α
  radial : z.B+1+1 ≤ H
  slack : H^45*ρ ≤ η
  positive : 0 < η
  tail : η*(1+(z.B+1))^2 ≤ 1
  floor : (z.σ/z.w)^2 ≤ z.α

namespace Tune

variable (p : Tune L z η ρ δ H)
include p

theorem tol_pos : 0 < ρ := by linarith only [p.shift.1,p.shift.2.2.2]

theorem stable (o : Bool) : Fiber.Stable o z.α (z.B+1) η ρ :=
  Mica.stable o p.envelope p.tol_pos.le p.tol p.resolution p.radial p.slack

theorem low (o : Bool) : area (𝑯 o : Site L → ℝ) ≤ leading η/z.w*𝑉 := by
  have he : Fiber.Mesh L (2*z.α/2) (z.B+1) z.w ρ := by
    rw [show 2*z.α/2 = z.α by ring];exact p.mesh
  have hu : Fiber.Stable false (2*z.α/2) (z.B+1) η ρ := by
    rw [show 2*z.α/2 = z.α by ring];exact p.stable _
  exact (Tariff.low_area he hu p.positive p.tol_pos.le o).trans_eq (by unfold leading;ring)

theorem high (hs : Mesh L z) (ha : 0 ≤ a) (hf : Tariff.Supported (2*z.α) z.B z.w f) (o : Bool) :
    radialPrice a z f o ≤ (1+z.ε)^3*(price a z.w η*z.w)*𝑉 := by
  have hα := hs.grid.angle
  have hh (q : Site L) (hq : 𝜇 q ≠ 0) : gap q 0 ≤ δ*z.w :=
    (Tray.width hs.small hq).trans p.range
  have hi := Tariff.high_fit (by positivity : 0 < 2*z.α) hs.width hs.tiny p.shift hf
    (Tray.nonnegative 𝒳 8) (Tray.probability hs.ready 8) hh o
  rw [show 2*z.α/2 = z.α by ring] at hi
  have ht : z.σ ≤ (z.B+1)*z.w := by linarith only [hs.inner,hs.w_le,hs.width]
  rw [radialPrice,mul_assoc ((1+z.ε)^3)]
  exact mul_le_mul_of_nonneg_left (billed ha hs.tiny p.mesh (by linarith only [hs.angle])
    hs.narrow p.floor ht hs.large p.positive p.tail p.tol_pos.le (p.stable _) hi)
    (by have := hs.eps; positivity)

end Tune

end Mica
end Moat
