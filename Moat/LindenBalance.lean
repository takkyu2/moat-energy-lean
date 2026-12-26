module

public import Moat.LindenEdge

/-! # The remote balance at a radial endpoint independent of the narrow angle
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Linden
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


open Moat.Meadow

theorem axis (p : Region L N j δ d A h r s) (hA : 64*A ≤ 1/1000) (hψ : State .hard N ψ)
    (ht : Screen.Limited T 8) (hu : Screen.Limited U 16)
    (he : Agree ψ T U (r/8)) (hc : Bridge.Centered ψ U s) (o : Bool) :
    |P ψ T (Axial.cap d h o) (Axial.cap d h o) + Thicket.diagonal ψ U o d r| ≤
      chargeAt (Canopy.look o ψ) N j δ d A h r := by
  have hh : 𝑋 ∘ Shear.turn o = Axial.cap d h o := by
    cases o
    · rfl
    exact Reed.turn_cap d h
  have hx := Linden.edge p hA (Canopy.state hψ o) (limit ht o) (limit hu o) (he.read o) (center hc o)
  rw [Canopy.pair,Canopy.pair,hh] at hx
  exact hx

def centerCost (ψ : Wave (Site L)) (N j : ℕ) (δ d A h r : ℝ) :=
  16*crossing ψ N j δ A h + ∑ o, chargeAt (Canopy.look o ψ) N j δ d A h r

theorem both (p : Region L N j δ d A h r s) (hA : 64*A ≤ 1/1000) (hψ : State .hard N ψ)
    (ht : Screen.Limited T 8) (hu : Screen.Limited U 16)
    (he : Agree ψ T U (r/8)) (hc : Bridge.Centered ψ U s) :
    |P ψ T (Axial.core d h) (Axial.core d h) + ∑ o, Thicket.diagonal ψ U o d r| ≤
      centerCost ψ N j δ d A h r := by
  have hf := separate p.toCaps hψ ht p.reach p.last
  have hg := (abs_sum_le_sum_abs ..).trans (sum_le_sum (s:=univ)
    fun o _ => Linden.axis p hA hψ ht hu he hc o)
  rw [sum_add_distrib] at hg
  rw [Linden.centerCost,abs_le]
  constructor <;> linarith only [abs_le.mp hf,abs_le.mp hg]


def rate (ψ : Wave (Site L)) (N j : ℕ) (δ d A h r t : ℝ) :=
  centerCost ψ N j δ d A h r + 16*36*(cost ψ t + cost ψ r)

theorem balance (p : Region L N j δ d A h r s) (hA : 64*A ≤ 1/1000) (hψ : State .hard N ψ)
    (hT : Screen.Limited T 8) (hU : Screen.Limited U 16)
    (he : Agree ψ T U (r/8)) (hc : Bridge.Centered ψ U s)
    (hα : 0 < α) (hα' : α ≤ 1/16)
    (ht : 0 < t) (hl : 1 ≤ t*L) (hn : (N:ℝ) ≤ t*𝑉) (hr : t ≤ r)
    (ha : ∀ o, |Thicket.diagonal ψ U o d r - Thicket.diagonal ψ U o (α/8) r| ≤ a) :
    |P ψ T (Axial.core d h) (Axial.core d h) + square ψ U (EdgeMask.remote α) t| ≤
      rate ψ N j δ d A h r t + 2*a := by
  have h₀ := Linden.both p hA hψ hT hU he hc
  have hs : 18*s ≤ 1/4 := by linarith only [p.close,p.small]
  have hr' : r ≤ 1/4 := by linarith only [p.span,p.close,p.small]
  have h₁ := diagonal hc hs hr' hα hα'
  have h₂ := variation hψ (hU.solo (by norm_num)) (EdgeMask.remote_unit α) ht hl hn hr
  have h₃ := P_shell hψ (hU.solo (by norm_num)) (ht.trans_le hr) (by linarith only [hr'])
    (hl.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)))
    (hn.trans (mul_le_mul_of_nonneg_right hr (volume_pos _).le))
  rw [Fintype.sum_bool] at h₀ h₁
  unfold Meadow.square at h₁ h₂ ⊢
  simp only [Screen.P_divided (by norm_num : (0:ℝ) < 16) ψ U] at h₁ ⊢
  rw [abs_le,Linden.rate]
  constructor <;> linarith only [abs_le.mp h₀,h₁,abs_le.mp h₂,abs_le.mp h₃,
    abs_le.mp (ha true),abs_le.mp (ha false)]

end Linden
end Moat
