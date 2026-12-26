module

public import Moat.AegisSupply
public import Moat.ReceiverLine

/-! # Private list estimate with the spatial guard and arbitrary extra modes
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

open Moat.Guard
variable {H : Type} [Fintype H] {W : Bool × K → H → Site L → ℝ}

theorem list_bound (hr : 1 < r) (hs : 0 < s) (hb : 0 ≤ b) (hq : Relay.common W (bothAxes Q))
    (ht : ∀ k, ∑ l, Spectral.area (W k l) ≤ b*volume L)
    (hf : Mirror.fee I r*(Spectral.area f/volume L) ≤ c)
    (y : Site L) (v : Wave (Space I (Site L))) :
    ∑ u, ‖Relay.privateList r j W 𝔙 y u v‖^2 ≤ (1/s^2+Mirror.fee I r*b/a)*‖v‖^2 := by
  have hp := Mirror.fee_pos I hr
  have hi : Guard.Included (scaled s (port r j (bothAxes Q) y)) (𝒟 y) :=
    fun w => (Guard.right _ _ w).trans (Guard.left _ _ w)
  have hu : ‖start r l f hc y v‖^2 ≤ ‖v‖^2 := by
    simpa only [one_mul] using Receiver.seed_bound hr l hc hf y v
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
  exact Receiver.created ha hs (mul_nonneg hp.le hb) hi
    (fun k => Receiver.part hq r j y k) (fun k => Receiver.trace hr j (ht k) y)
    (port r i P y) (start r l f hc y v)

end Aegis
end Moat
