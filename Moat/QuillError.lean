module

public import Moat.QuillJoint

/-! # Absorbing the pure two-creation remainder into the measured energy
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Quill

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

def extra (a r h D : ℝ) := lossFactor a*(2*r*h*(4^4*D))

def tails (a r h g₀ b D η : ℝ) :=
  lossFactor a*((6*r^2/h)*(4^6*b*2+4^6*D*(1/g₀)+4^8*D*((2+2*η^2)/g₀)))

theorem defect (ha : 0 ≤ a) (hh : 0 < h) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (h₁ : single d 𝔾 𝕊 ≤ 2*R) (h₂ : single d 𝔾 𝕋 ≤ 1/g₀*R)
    (h₃ : Skein.pair d 𝔾 𝕋 ≤ (2+2*η^2)/g₀*R) :
    Flux.defect a r h d b D S U V ψ ≤
      extra a r h D * Relay.energy r V ψ + tails a r h g₀ b D η * R := by
  have hf : 0 ≤ lossFactor a := by unfold lossFactor; positivity
  have he : raw 𝕋 = Relay.energy r V ψ := rfl
  rw [Flux.defect,Skein.remainder,he]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4^6*b))
      (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4^6*D)))
      (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 4^8*D)))
      (by positivity : 0 ≤ 6*r^2/h))) hf).trans_eq ?_
  unfold extra tails
  ring

theorem combine (ha : 0 ≤ a) (hh : 0 < h) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (h₁ : single d 𝔾 𝕊 ≤ 2*R) (h₂ : single d 𝔾 𝕋 ≤ 1/g₀*R)
    (h₃ : Skein.pair d 𝔾 𝕋 ≤ (2+2*η^2)/g₀*R)
    (ht : r*((1+a*t^2)/𝑉*β) ≤ K)
    (hy : r^2*((2/𝑉)*(A*Y))+extra a r h D ≤ K*g₀) (hk : 0 ≤ K)
    (hw : Ray.quota r U ψ + g₀*Relay.energy r V ψ ≤ W) :
    r*((1+a*t^2)/𝑉 * (β*Ray.quota r U ψ)) +
      r^2*((2/𝑉)*(A*(Y*Relay.energy r V ψ))) + Flux.defect a r h d b D S U V ψ ≤
    K*W + tails a r h g₀ b D η * R := by
  have hq : 0 ≤ Ray.quota r U ψ := sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ Relay.energy r V ψ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith only [defect ha hh hb hD h₁ h₂ h₃,mul_le_mul_of_nonneg_right ht hq,
    mul_le_mul_of_nonneg_right hy hv,mul_le_mul_of_nonneg_left hw hk]

end Quill
end Moat
