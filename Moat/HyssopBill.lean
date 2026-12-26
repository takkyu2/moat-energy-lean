module

public import Moat.HyssopDisk

/-! # Squared error from the two physical synthesis errors
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Hyssop
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Axial
open Contour LZ Tiles Moat.Balsa Moat.Tansy Moat.Quill Moat.Flax
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Z : Finset (Site L)} {n ε x C w α B θ a e b H r : ℝ}
    {k l v P q ζ : Site L} {o i : Bool} {z : Size}
    {Y : Bool → Site L → E} {φ : Momentum → ℝ}
    {T : Skein.Input L (Bool × Axial.Label L) E}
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
variable {U V : Site L → Site L → E} {f : Site L → ℝ}
local notation "𝕄" => (PairLog.contact 1)

def main (C : ℝ) := 288*C^2*(2*C^2*2)

def error (C e u : ℝ) := 288*C^2*(2*(2*(2*C)^2*e + 2*(2*u)^2*2))

set_option maxHeartbeats 600000 in
theorem bill (s : Mesh L z) (hd : Offset.Tame C φ) (hn : 0 < n)
    (hw : 𝒲 ≤ 𝑼/4) (he : 0 ≤ e)
    (hm : ∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2 ≤ 2*(n*𝑉))
    (hd' : discrepancy n 𝒳 Z 8 T Y ≤ e*(n*𝑉))
    (ht : Mint.Near 𝒲 𝑩 𝔇) (hi : Mint.Near 𝒲 𝑩 𝑰)
    (hf : ∀ P q o, fourier (Y o) (P+q) ≠ 0 → |𝒈 P q o - 𝒅 P (P+q) o| ≤ 2*𝜂) :
    𝕄 𝑰 ≤ main C * (z.w*𝑯) ∧ 𝕄 (𝔇-𝑰) ≤ Hyssop.error C e 𝜂 * (z.w*𝑯) := by
  have hu : 𝒲 ≤ 1/2 := by linarith only [hw,s.angle]
  have hc := zero_lt_one.trans_le hd.one
  have hl : 1 ≤ 𝒲*L := s.fine.trans (mul_le_mul_of_nonneg_right (by
    linarith only [s.width,le_mul_of_one_le_left s.width.le hd.one]) (by positivity))
  rw [sum_comm] at hm
  constructor
  · refine disk (f:=fun ζ => 2*C^2*∑ o, ‖fourier (Y o) ζ‖^2) s.width hn hc hu hl
      (by positivity) (fun _ _ h => (hi _ _ h).1) (Hyssop.model hn hd z.w) ?_
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*C^2)).trans_eq (by ring)
  have h₀ := Mint.diff ht hi
  refine disk (f:=fun ζ => 2*(2*(2*C)^2 *
    (∑ o, ‖𝖒 • 𝒓 o ζ-fourier (Y o) ζ‖^2) +
    2*(2*𝜂)^2*∑ o, ‖fourier (Y o) ζ‖^2)) s.width hn hc hu hl (by positivity)
    (fun _ _ h => (h₀ _ _ h).1) (fun P q => point s hd hn P q (hf P q)) ?_
  rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum]
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 2*(2*C)^2))
    (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*(2*𝜂)^2))) zero_le_two).trans_eq
    (by ring)

end Hyssop
end Moat
