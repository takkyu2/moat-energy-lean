module

public import Moat.HyssopBill

/-! # Torus dilation error with a raw occupancy guard
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Hyssop
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Axial
open Contour LZ Tiles Moat.Balsa Moat.Tansy Moat.Quill Moat.Flax
variable {L : ℕ} [NeZero L] {I : Type}
    {Z : Finset (Site L)} {n ε x C w α B θ a e b H r : ℝ}
    {k l v P q ζ : Site L} {o i : Bool} {z : Size}
    {Y : Bool → Site L → Wave I} {φ : Momentum → ℝ}
    {T : Skein.Input L (Bool × Axial.Label L) (Wave I)}
local notation "𝑉" => volume L
local notation "𝜎" => z.σ
local notation "𝜃" => z.θ
local notation "𝒳" => (Cloud.part L z.u)
local notation "𝑩" => z.w/(32*C)
local notation "𝑼" => z.α
local notation "𝒲" => (8*(C*z.w))
local notation "𝔇" => (Tansy.added 𝒳 Z 8 z.w 𝑩 𝑼 φ T)
local notation "𝜹" => (2*((8:ℕ):ℝ)*z.u)
local notation "𝜂" => (C*(z.w⁻¹*(12*(2*𝜹))))
local notation "𝑯" => (z.w/n*𝑉)
set_option exponentiation.threshold 5000

local notation "𝑰" => (ideal z.w n φ Y)
local notation "𝒇" => (displacement 𝒳 8 z.w φ)
local notation "𝒔" => (screen 𝒳 8 𝑩 𝑼)
local notation "𝒅" => (Hyssop.weight z.w φ)
local notation "𝒈" => (Hyssop.gate z C φ)
local notation "𝒓" => (Tansy.view 𝒳 Z 8 T)
local notation "𝖓" => ((4*n:ℝ):ℂ)
local notation "𝖒" => ((2*n:ℝ):ℂ)

open Moat.PairLog
variable {U V : Site L → Site L → Wave I} {f : Site L → ℝ}
local notation "𝕄" => (PairLog.contact 1)

variable {τ b' g J : ℝ}
local notation "𝓔" => (Hyssop.error C e 𝜂)
local notation "𝓓" => (2*(Hyssop.main C+𝓔))

def smoothing (z : Size) (r e : ℝ) :=
  2*e + 16*Tansy.constant*((2*((8:ℕ):ℝ)*z.u)/r)^2

theorem smooth (s : Mesh L z) (hz : Frame r Z) (hn : 0 < n)
    (hd : Holly.mismatch n Z T Y ≤ e*(n*𝑉)) (ht : Skein.raw T ≤ 𝑉/n) :
    discrepancy n 𝒳 Z 8 T Y ≤ smoothing z r e * (n*𝑉) := by
  have hh := blend hz s.ready s.small n 8 T Y
  refine hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hd zero_le_two)
    (mul_le_mul_of_nonneg_left ht ?_)).trans_eq ?_)
  · unfold Tansy.constant
    positivity
  unfold smoothing
  field_simp
  ring

theorem smoothing_pos (z : Size) (r : ℝ) (he : 0 ≤ e) : 0 ≤ smoothing z r e := by
  unfold smoothing Tansy.constant
  positivity

end Hyssop
end Moat
