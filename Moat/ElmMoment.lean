module

public import Moat.ElmAppend
public import Moat.AzaleaLow

/-! # Bounds from the two simultaneous occupation tests
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Elm
open Moat.Skein Moat.Mirror Moat.Quill
variable {L : ℕ} [NeZero L] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {a r h d b D A t β R Y η g₀ M W : ℝ} {S : Finset (Site L)}
    {ψ : Wave (Site L)} {U : Bool → Mirror.Test I L} {V : Site L → J → Op I (Site L)}
    {T : Input L K (Wave (Space I (Site L)))}
local notation "𝑉" => volume L
local notation "𝕊" => Stem.input r U ψ
local notation "𝕋" => Flux.incoming r V ψ
local notation "𝔾" => Aegis.main I r S

variable {P Q : ℝ}

theorem separate (hm : Skein.single d 𝔾 T + Skein.pair d 𝔾 T ≤ Q) :
    Skein.single d 𝔾 T ≤ Q ∧ Skein.pair d 𝔾 T ≤ Q := by
  exact ⟨(le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    Guard.twice_nonneg _ _)).trans hm, (le_add_of_nonneg_left
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => LocalTest.mass_nonneg _ _)).trans hm⟩

theorem high (ha : 0 ≤ a) (hr : 0 ≤ r) (hh : 0 < h) (hD : 0 ≤ D)
    (ht : raw T ≤ P) (hm : Skein.single d 𝔾 T + Skein.pair d 𝔾 T ≤ Q) :
    leftover a r h d D S T ≤ lossFactor a * (2*r*h*(4^4*D*P)+(6*r^2/h)*
      (4^6*D*Q+4^8*D*Q)) := by
  obtain ⟨h₁,h₂⟩ := separate hm
  have hf : 0 ≤ lossFactor a := by unfold lossFactor; positivity
  unfold leftover
  gcongr

theorem low (ha : 0 ≤ a) (hr : 0 ≤ r) (hD : 0 ≤ D)
    (ht : raw T ≤ P) (hm : Skein.single d (Aegis.main I r ∅) T +
      Skein.pair d (Aegis.main I r ∅) T ≤ Q) :
    Azalea.small a r d D T ≤ (1+9*a)*(2*r^2*(D*P) + (2*r*1*(4^4*D*P) +
      (6*r^2/1)*(4^6*D*Q + 4^8*D*Q))) := by
  obtain ⟨h₁,h₂⟩ := separate hm
  unfold Azalea.small
  gcongr

end Elm
end Moat
