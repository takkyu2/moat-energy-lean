module

public import Moat.MeadowEdge

/-! # Transfer and cost in both orientations
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Meadow
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral
open Moat.Dual Moat.Aperture Moat.Record Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q i l : Site L}
    {Z Y W : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s ξ : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {T U : Tag L} {o : Bool}
local notation "𝑉" => volume L
local notation "𝑋" => innerCut L d h
local notation "𝑌" => Axial.cap (L:=L) d h true
local notation "𝑬" => edges L (16*δ^2) h


theorem limit (ht : Screen.Limited T a) (o : Bool) : Screen.Limited (Canopy.read o T) a := by
  cases o
  · exact ht
  refine ⟨Reed.clean ht.1,fun x φ => ?_⟩
  change ‖Reed.rot L (T (turn L x) (Reed.rot L φ))‖ ≤ _
  simpa only [Reed.rot,embed_norm] using ht.2 (turn L x) (Reed.rot L φ)

omit [NeZero L] in
theorem flip_gap (k q : Site L) : gap (turn L k+turn L q) 0 = gap (k+q) 0 :=
  Shear.turn_gap true (k+q) 0

theorem flip_atom (ψ : Wave (Site L)) (T : Tag L) (k q : Site L) :
    Spectral.atom (rotated ψ) (Reed.spinTag T) k q =
      Spectral.atom ψ T (turn L k) (turn L q) :=
  Reed.turn_atom ψ T (turn L k) (turn L q)

theorem Agree.read (he : Agree ψ T U b) (o : Bool) :
    Agree (Canopy.look o ψ) (Canopy.read o T) (Canopy.read o U) b := by
  cases o
  · exact he
  intro k q hk
  simp only [Canopy.look,Canopy.read,↓reduceIte,flip_atom]
  exact he _ _ (by rwa [flip_gap])

theorem center (hc : Bridge.Centered ψ U s) (o : Bool) :
    Bridge.Centered (Canopy.look o ψ) (Canopy.read o U) s := by
  cases o
  · exact hc
  intro k q hk
  simp only [Canopy.look,Canopy.read,↓reduceIte,flip_atom] at hk
  rw [←flip_gap]
  exact hc _ _ hk

theorem axis (p : Region L N j δ d A h r s) (hψ : State .hard N ψ)
    (ht : Screen.Limited T 8) (hu : Screen.Limited U 16)
    (he : Agree ψ T U (r/8)) (hc : Bridge.Centered ψ U s) (o : Bool) :
    |P ψ T (Axial.cap d h o) (Axial.cap d h o) + Thicket.diagonal ψ U o d r| ≤
      chargeAt (Canopy.look o ψ) N j δ d h r := by
  have hh : 𝑋 ∘ Shear.turn o = Axial.cap d h o := by
    cases o
    · rfl
    exact Reed.turn_cap d h
  have hx := edge p (Canopy.state hψ o) (limit ht o) (limit hu o) (he.read o) (center hc o)
  rw [Canopy.pair,Canopy.pair,hh] at hx
  exact hx

def centerCost (ψ : Wave (Site L)) (N j : ℕ) (δ d A h r : ℝ) :=
  16*crossing ψ N j δ A h + ∑ o, chargeAt (Canopy.look o ψ) N j δ d h r

theorem both (p : Region L N j δ d A h r s) (hψ : State .hard N ψ)
    (ht : Screen.Limited T 8) (hu : Screen.Limited U 16)
    (he : Agree ψ T U (r/8)) (hc : Bridge.Centered ψ U s) :
    |P ψ T (Axial.core d h) (Axial.core d h) + ∑ o, Thicket.diagonal ψ U o d r| ≤
      centerCost ψ N j δ d A h r := by
  have hf := separate p.toCaps hψ ht p.reach p.last
  have hg := (abs_sum_le_sum_abs ..).trans (sum_le_sum (s:=univ)
    fun o _ => axis p hψ ht hu he hc o)
  rw [sum_add_distrib] at hg
  rw [centerCost,abs_le]
  constructor <;> linarith only [abs_le.mp hf,abs_le.mp hg]

end Meadow
end Moat
