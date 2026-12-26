module

public import Moat.AegisRecord
public import Moat.BeaconGive

/-! # Delivering the two-channel signal from the locally guarded record
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aegis

open Moat.Cloud Moat.Pane Moat.Mirror Moat.Spectral Moat.Receiver Moat.LocalTest
variable {L : ℕ} [NeZero L] {S : Finset (Site L)}
  {I J K E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype E]
  {i o j l m n : I} {a b c r d s θ t u : ℝ} {ψ : Wave (Site L)}
  {P : Bool × K → Site L → ℝ} {Q : Bool → J → Site L → ℝ}
  {e : E → Site L → ℝ} {f : Site L → ℝ}
  {G : Site L → Space I (Site L) → ℂ}
local notation "𝑉" => volume L

variable [Nonempty I] {ha : 0 < a} {hc : 0 < c}
local notation "𝒟" => reserve d a r s o j m n e Q S
local notation "𝒫" => port r i P
local notation "𝑯" => main I r S
local notation "𝑸" => twin r m n S
local notation "𝔼" => extra r o j s e (bothAxes Q)


open Moat.Dual
variable {β : ℝ} {B : Bool → K → Site L → ℝ}
local notation "𝔘" => front d r s i o j l m n P e Q f S ha hc
local notation "𝔙" => rear d r s i o j l m n P e Q f S ha hc

theorem front_eq : 𝔘 = Sill.give r i (groups P) 𝔙 := by
  funext b y
  apply LinearMap.ext
  intro x
  simp only [front,view,LinearMap.comp_apply,occ_apply,Sill.give,LinearMap.sum_apply]
  rfl

theorem supply (hr : 1 < r) (hf : Mirror.fee I r*(area f/volume L) ≤ c)
    (hβ : 0 < β) (hb : 0 ≤ b)
    (hp : ∀ p y, RowBound (packets (B p) y) b)
    (he : ∀ p y, Guard.Included (scaled β (port r o (B p) y)) (𝔼 y)) :
    let R := Sill.give r o B 𝔙
    (∀ p y, idle r (R p y)) ∧
    ∀ p y v, ‖R p y v‖^2 ≤ (Mirror.fee I r*b/a + 1/β^2)*‖v‖^2 := by
  have hq := Mirror.fee_pos I hr
  refine ⟨Beacon.give_idle (idle_both d r s i o j l m n P e Q f S ha hc).2 o _,?_⟩
  intro p y v
  have hi : Guard.Included (scaled β (port r o (B p) y)) (𝒟 y) :=
    fun x => (he p y x).trans (Guard.left _ _ x)
  have hw := Beacon.guard hr ha hβ hb o (hp p y) hi (port r i P y) (start r l f hc y v)
  simp only [Sill.give,LinearMap.sum_apply,LinearMap.comp_apply]
  refine hw.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa only [one_mul] using Receiver.seed_bound hr l hc hf y v

end Aegis
end Moat
