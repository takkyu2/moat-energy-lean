module

public import Moat.HazelMesh
public import Moat.QuillError

/-! # Preserving the gain under the kinetic and commutator bounds
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Laurel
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


theorem account (ha : 0 ≤ a) (hh : 0 < h) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (h₁ : single d 𝔾 𝕊 ≤ 2*R) (h₂ : single d 𝔾 𝕋 ≤ 1/g₀*R)
    (h₃ : Skein.pair d 𝔾 𝕋 ≤ (2+2*η^2)/g₀*R)
    (ht : r*((1+a*t^2)/𝑉*β) ≤ K)
    (hy : r^2*((2/𝑉)*(A*Y))+extra a r h D ≤ K*g₀) (hk : 0 ≤ K)
    (J₀ : ℝ) :
    r*((1+a*t^2)/𝑉 * (β*Ray.quota r U ψ-J₀)) +
      r^2*((2/𝑉)*(A*(Y*Relay.energy r V ψ))) + Flux.defect a r h d b D S U V ψ ≤
    K*(Ray.quota r U ψ+g₀*Relay.energy r V ψ) + tails a r h g₀ b D η * R - r*((1+a*t^2)/𝑉*J₀) := by
  have he := Quill.combine ha hh hb hD h₁ h₂ h₃ ht hy hk le_rfl
  rw [mul_sub _ _ J₀,mul_sub r]
  linarith only [he]

def coefficient : ℝ := 1+Hazel.multiplier 6

theorem coefficient_one : 1 ≤ coefficient :=
  le_add_of_nonneg_right (Hazel.multiplier_pos _).le

theorem enlarge {z : Size} (ha : 0 ≤ a) (hh : 0 < h)
    (hb : 0 ≤ Quill.directCost z) (hD : 0 ≤ D) (hg : 0 < g₀) (η r : ℝ) :
    Quill.tails a r h g₀ (Hazel.cost z) D η ≤
      coefficient * Quill.tails a r h g₀ (Quill.directCost z) D η := by
  have hp : 0 ≤ Skein.lossFactor a := by unfold Skein.lossFactor;positivity
  unfold Quill.tails
  rw [Hazel.cost_eq,mul_left_comm coefficient,mul_left_comm coefficient (6*r^2/h)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hp
  rw [mul_add coefficient,mul_add coefficient]
  refine add_le_add (add_le_add ?_ (le_mul_of_one_le_left (by positivity) coefficient_one))
    (le_mul_of_one_le_left (by positivity) coefficient_one)
  unfold coefficient
  linarith only [hb]

end Laurel
end Moat
