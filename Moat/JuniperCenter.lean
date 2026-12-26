module

public import Moat.JuniperAxis
public import Moat.JuniperEdges
public import Moat.PineWitness

/-! # Scalar bound on the center from concentration at the four tips
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Juniper
open Moat.Chords Moat.Across Moat.Spectral Moat.Side Moat.Aperture
variable {L N j : ℕ} [NeZero L] {ψ : Wave (Site L)}
    {x r s δ d h t A w ν κ J ξ θ α : ℝ}
local notation "𝑉" => volume L
local notation "𝑆" => edges L (16*δ^2) h

variable (p : Size ψ N ν κ)
include p

def price (ν κ ξ J d A h r t : ℝ) :=
  16*cross ν κ ξ J A h + 2*center ν κ ξ J d A h r +
    16*36*(κ/√t+κ/√r)

theorem Size.price (hd : 0 < d) (ha : 0 < A) (hh : 0 < h) (hr : 0 < r) (ht : 0 < t)
    (hj : (j:ℝ)+1 ≤ J) (hl : ∀ o, escaped (Canopy.look o ψ) N δ h ≤ ξ*𝑉) (hξ : 0 ≤ ξ) :
    Linden.rate ψ N j δ d A h r t ≤ Juniper.price ν κ ξ J d A h r t*𝑉 := by
  have h₀ := p.cross ha hh hj (hl false) hξ
  have h₁ := (p.spin true).center hd ha hh hr hj (hl true) hξ
  have h₂ := (p.spin false).center hd ha hh hr hj (hl false) hξ
  rw [Linden.rate,Linden.centerCost,Fintype.sum_bool,Juniper.price]
  linarith only [h₀,h₁,h₂,p.cost ht,p.cost hr]

def motion (ν κ α t Δ : ℝ) := 16*(36*(κ/√t) + 4*(1024*10*10*Δ/α)*ν)

theorem Size.shift (α Δ : ℝ) (ht : 0 < t) :
    Pine.shift ψ α t ν Δ ≤ motion ν κ α t Δ*𝑉 := by
  rw [Pine.shift,motion]
  linarith only [p.cost ht]

set_option exponentiation.threshold 6000

theorem Size.complete (hψ : State .hard N ψ)
    (hx : 0 < x) (hx' : x ≤ 1/10^100) (hL : 10^11 ≤ x^1198*L)
    (hN : (N:ℝ) ≤ 2*x^1600*𝑉) (hE : kinetic ψ ≤ x^4000*𝑉)
    (hd : 0 < d) (ha : 0 < A) (hh : 0 < h) (hr : 0 < r) (ht : 0 < t)
    (hj : (j:ℝ)+1 ≤ J) :
    Linden.rate ψ N j (x^404) d A h r t ≤
      Juniper.price ν κ (x^1601+x^4000/h^2) J d A h r t*𝑉 :=
  p.price hd ha hh hr ht hj (spins hψ hh hx hx' hL hN hE) (by positivity)

end Juniper
end Moat
