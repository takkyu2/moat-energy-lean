module

public import Moat.MeadowRemote

/-! # Central reading compared to the full remote sector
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


def rate (ψ : Wave (Site L)) (N j : ℕ) (δ d A h r t : ℝ) :=
  centerCost ψ N j δ d A h r + 16*36*(cost ψ t + cost ψ r)

theorem balance (p : Region L N j δ d A h r s) (hψ : State .hard N ψ)
    (hT : Screen.Limited T 8) (hU : Screen.Limited U 16)
    (he : Agree ψ T U (r/8)) (hc : Bridge.Centered ψ U s)
    (hα : 0 < α) (hα' : α ≤ 1/16)
    (ht : 0 < t) (hl : 1 ≤ t*L) (hn : (N:ℝ) ≤ t*𝑉) (hr : t ≤ r)
    (ha : ∀ o, |Thicket.diagonal ψ U o d r - Thicket.diagonal ψ U o (α/8) r| ≤ a) :
    |P ψ T (Axial.core d h) (Axial.core d h) + square ψ U (EdgeMask.remote α) t| ≤
      rate ψ N j δ d A h r t + 2*a := by
  have h₀ := both p hψ hT hU he hc
  have hs : 18*s ≤ 1/4 := by linarith only [p.close,p.small]
  have hr' : r ≤ 1/4 := by linarith only [p.span,p.close,p.small]
  have h₁ := diagonal hc hs hr' hα hα'
  have h₂ := variation hψ (hU.solo (by norm_num)) (EdgeMask.remote_unit α) ht hl hn hr
  have h₃ := P_shell hψ (hU.solo (by norm_num)) (ht.trans_le hr) (by linarith only [hr'])
    (hl.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)))
    (hn.trans (mul_le_mul_of_nonneg_right hr (volume_pos _).le))
  rw [Fintype.sum_bool] at h₀ h₁
  unfold square at h₁ h₂ ⊢
  simp only [Screen.P_divided (by norm_num : (0:ℝ) < 16) ψ U] at h₁ ⊢
  rw [abs_le,rate]
  constructor <;> linarith only [abs_le.mp h₀,h₁,abs_le.mp h₂,abs_le.mp h₃,
    abs_le.mp (ha true),abs_le.mp (ha false)]

end Meadow
end Moat
