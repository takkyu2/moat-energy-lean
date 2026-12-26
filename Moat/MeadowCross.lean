module

public import Moat.MeadowCharge

/-! # The unfiltered cross term between perpendicular axes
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


def crossing (ψ : Wave (Site L)) (N j : ℕ) (δ A h : ℝ) :=
  Side.faceCost ψ N j A h + 36*cost ψ (A^2) + 4000*toll ψ N A h +
    2*charge ψ N δ A h

theorem cross (p : Caps L N δ d A h) (hψ : State .hard N ψ) (hs : Solo T)
    (hj : 3 ≤ 4^j*h) (hj' : 4^j*h ≤ 12) :
    |P ψ T 𝑋 𝑌| ≤ crossing ψ N j δ A h := by
  have hd := p.toScales.pos
  have hA : A ≤ 1/1000 := by linarith only [p.bound]
  have hu : d ≤ A := by linarith only [p.wide,hd]
  have ht : h ≤ A^2 := by linarith only [p.short,p.low]
  have ht' : A^2 ≤ A := by nlinarith only [p.posA,p.bound]
  have h₀ := trunc_price hψ hs p.posA hA p.low p.fine p.few p.short ht
    (by linarith only [ht',hA]) j hj hj'
  have h₁ := Bridge.variation hψ hs A p.posA hA p.low ht ht' p.fine
  have h₂ := move p hψ hs hu le_rfl hu le_rfl
  have h₃ := change p hψ hs (inner_unit L A h) (inner_unit L d h) (wide_eq p)
    (second p).1 (second p).2
  unfold Bridge.mixed at h₁ h₂
  rw [crossing,abs_le]
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃]

theorem separate (p : Caps L N δ d A h) (hψ : State .hard N ψ)
    (hl : Screen.Limited T 8) (hj : 3 ≤ 4^j*h) (hj' : 4^j*h ≤ 12) :
    |P ψ T (Axial.core d h) (Axial.core d h) -
      ∑ o, P ψ T (Axial.cap d h o) (Axial.cap d h o)| ≤ 16*crossing ψ N j δ A h := by
  have hc : Axial.core (L:=L) d h = 𝑌 + 𝑋 := by
    funext k
    rw [Axial.core,Fintype.sum_bool]
    rfl
  have he : Axial.cap (L:=L) d h false = 𝑋 := rfl
  have hx := cross p hψ (hl.solo (by norm_num)) hj hj'
  rw [hc,P_add,P_add_right,P_add_right,Fintype.sum_bool,he,P_swap ψ T 𝑌 𝑋,
    Screen.P_divided (by norm_num : (0:ℝ) < 8) ψ T 𝑋 𝑌,abs_le]
  constructor <;> linarith only [abs_le.mp hx]

end Meadow
end Moat
