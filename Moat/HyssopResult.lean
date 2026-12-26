module

public import Moat.HyssopBill

/-! # Substituting the signed model in the localized charge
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

variable {τ b' g J : ℝ}
local notation "𝓔" => (Hyssop.error C e 𝜂)
local notation "𝓓" => (2*(Hyssop.main C+𝓔))

set_option maxHeartbeats 850000 in
theorem result (s : Mesh L z) (hd : Offset.Tame C φ) (hL : 4 ∣ L)
    (h : Ribbon.Scale x L α B z.w) (hc : C ≤ 1/x) (he : ε ≤ 1)
    (ht : θ ≤ x^360) (hs : Active θ (ε*z.w) Y)
    (hb : 3*𝜎 < 𝑩) (hw : 𝒲 ≤ 𝑼/4)
    (hx : 4*x^350 ≤ 1/8) (hu : 𝒲+𝜹 ≤ 1/4)
    (hr : 2*C*(2*𝑩+𝜹+ε*z.w+4*x^350*(4*(C*z.w))) ≤ z.w)
    (ha : θ+𝒲+𝜹 ≤ 𝑼/2)
    (hn : 0 < n) (he₀ : 0 ≤ e) (hτ : 0 < τ) (ha₀ : 0 ≤ a)
    (hm : ∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2 ≤ 2*(n*𝑉))
    (hd' : discrepancy n 𝒳 Z 8 T Y ≤ e*(n*𝑉))
    (h₁ : 𝕄 U ≤ b*J) (h₂ : 𝕄 (U-V) ≤ g*𝑯+b'*J) :
    Lime.diagonal 𝜎 𝔇 + 4*Anise.signed 𝜎 𝔇 U + 2*Lime.exchange 𝜎 𝔇 𝔇 + contact a 𝔇 ≤
      Lime.diagonal 𝜎 𝑰 + 4*Anise.signed 𝜎 𝑰 V +
      (Mint.front C τ b b' * J + Mint.side C τ a z.w 𝓓 𝓔 g * 𝑯) := by
  obtain ⟨hW,hI,hF⟩ := Hyssop.localize (T:=T) (Z:=Z) (n:=n) s hd hL h hc he ht hs hb hw hx hu hr ha
  obtain ⟨hi,hd₁⟩ := Hyssop.bill s hd hn hw he₀ hm hd' hW hI hF
  have hu' : 𝒲 ≤ 1/2 := by linarith only [hw,s.angle]
  have hc' := zero_lt_one.trans_le hd.one
  have hl : 1 ≤ 𝒲*L := s.fine.trans (mul_le_mul_of_nonneg_right (by
    linarith only [s.width,le_mul_of_one_le_left s.width.le hd.one]) (by positivity))
  have hl' : 1 ≤ 𝑩*L := s.large.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hb,s.narrow]) (by positivity))
  refine Mint.result s.width hc' hτ ha₀ hu' hl hl' hW hI ?_ ?_ hd₁ h₁ h₂ 𝜎
  · exact (plus 𝔇 𝑰).trans ((mul_le_mul_of_nonneg_left (add_le_add hi hd₁) zero_le_two).trans_eq
      (by ring))
  linarith only [hi,hd₁,Mint.positive 𝑰,Mint.positive (𝔇-𝑰)]

end Hyssop
end Moat
