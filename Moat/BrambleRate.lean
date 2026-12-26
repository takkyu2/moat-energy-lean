module

public import Moat.BramblePrice
public import Moat.BrambleBound

/-! # A scalar upper bound on the mass of the physical source
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bramble
open Moat.Chords Moat.Shear Moat.Spectral Moat.Loam Moat.Wren
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v P ζ k l : Site L} {o : Bool} {p w n e r t a b ε θ H : ℝ}
    {U : Site L → Site L → E} {Y : Bool → Site L → E}
local notation "𝑉" => volume L
local notation "𝑶" => Loam.cut p w
local notation "𝑍" => (fun v => Lagoon.combine (fun o => target w o v) Y)
local notation "𝑴" => (∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)
local notation "𝑹" => Flax.model p w n Y
local notation "𝑯" => (w/n*𝑉)
variable {α B x : ℝ}
open Moat.Flax Moat.Gauge Moat.Ribbon
set_option maxHeartbeats 720000
variable {τ : ℝ}
local notation "𝙘" => (Contour.contactD*Contour.phaseI^2)
def radialCost (p x : ℝ) :=
  𝙘 + (8*(x^6*π) + Ribbon.deficit (p^6) (1/p) Gauge.contact)

def sourceCost (τ p ε x : ℝ) := 64*Loam.leak p +
  (1+τ)*((1+ε)*radialCost p x / 8) + (1+1/τ)*(ε/p)

def rate (τ p ε x s : ℝ) := Cactus.factor τ s / 2 * sourceCost τ p ε x

theorem bound (hx : Scale x L (p^6) (1/p) w) (hw' : w ≤ 1/4) (ht : θ ≤ 1/8)
    (hn : 0 < n) (he : 0 ≤ ε) (hτ : 0 < τ)
    (hs : Active θ w Y) (hm : |𝑴-n*𝑉| ≤ ε*(n*𝑉))
    (ho : Lime.bill (Lime.tail 𝑶 (fun _ _ => 1)) U ≤ Loam.leak p * (64*𝑯))
    (hc : Lime.bill (Lime.mask 𝑶) (U-𝑹) ≤ ε/p*𝑯) :
    Lime.bill (fun _ _ => 1) U ≤ sourceCost τ p ε x * 𝑯 := by
  have hw := hx.width
  have hv := volume_pos L
  have hh := price (α:=p^6) (p:=p) le_rfl le_rfl hw hn hs hw' ht
    (show 𝑴 ≤ (1+ε)*(n*𝑉) by linarith only [(abs_le.mp hm).2])
  have hp : table L (p^6) (1/p) w ≤ radialCost p x := by
    unfold radialCost table
    linarith only [(abs_le.mp (Gauge.contact_energy hx)).2]
  have hv' : Lime.bill (fun _ _ => 1) 𝑹 ≤ (1+ε)*radialCost p x / 8 * 𝑯 :=
    hh.trans (by gcongr)
  refine (split hτ 𝑶 (fun P v h => (Flax.live h).1) (V:=𝑹) (U:=U)).trans ?_
  exact (add_le_add (add_le_add ho (mul_le_mul_of_nonneg_left hv' (by positivity)))
    (mul_le_mul_of_nonneg_left hc (by positivity))).trans_eq (by unfold sourceCost;ring)

end Bramble
end Moat
