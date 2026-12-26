module

public import Moat.QuillError

/-! # Separate the signed finite term from the cost per particle
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Clove
open Moat.Quill

open Moat.Chords Moat.Shear Moat.Compass Moat.Vane Moat.Spectral
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]
    {Z : Finset (Site L)} {a b c h r D : ℝ} {k p q v : Site L}
local notation "𝑉" => volume L

open Moat.Skein Moat.Aegis Moat.Mirror Moat.Receiver
variable {d A Y β R g₀ K t W η : ℝ} {S : Finset (Site L)}
    {ψ : Wave (Site L)} {U : Bool → Mirror.Test I L} {V : Site L → J → Op I (Site L)}
local notation "𝕊" => Stem.input r U ψ
local notation "𝕋" => Flux.incoming r V ψ
local notation "𝔾" => Aegis.main I r S

variable {M : ℝ}

theorem account (ha : 0 ≤ a) (hh : 0 < h) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (h₁ : single d 𝔾 𝕊 ≤ 2*R) (h₂ : single d 𝔾 𝕋 ≤ 1/g₀*R)
    (h₃ : Skein.pair d 𝔾 𝕋 ≤ (2+2*η^2)/g₀*R)
    (ht : r*((1+a*t^2)/𝑉*β) ≤ K)
    (hy : r^2*Y+extra a r h D ≤ K*g₀) (hk : 0 ≤ K)
    (hw : Ray.quota r U ψ + g₀*Relay.energy r V ψ ≤ W) :
    r*((1+a*t^2)/𝑉 * (β*Ray.quota r U ψ)) +
      r^2*(Y*Relay.energy r V ψ+M) + Flux.defect a r h d b D S U V ψ ≤
    K*W + tails a r h g₀ b D η * R + r^2*M := by
  have hq : 0 ≤ Ray.quota r U ψ := sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ Relay.energy r V ψ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith only [Quill.defect ha hh hb hD h₁ h₂ h₃,mul_le_mul_of_nonneg_right ht hq,
    mul_le_mul_of_nonneg_right hy hv,mul_le_mul_of_nonneg_left hw hk]

end Clove
end Moat
