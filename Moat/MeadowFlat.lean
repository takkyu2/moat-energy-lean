module

public import Moat.MeadowMixed

/-! # Transfer of the central pair through a window constant near zero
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


def Agree (ψ : Wave (Site L)) (T U : Tag L) (b : ℝ) :=
  ∀ k q, gap (k+q) 0 ≤ 18*b → Spectral.atom ψ T k q = Spectral.atom ψ U k q

theorem flat (hz : Plateau.Window r s ξ Z) (ψ : Wave (Site L)) (T : Tag L) :
    Agree ψ T (Sieve.mask (Plateau.gate Z (disk L s) (disk L (s+16*r))) T) (r/8) := by
  intro k q he
  rw [Sieve.atom,(Plateau.values hz).2.1 _ (by linarith only [he,hz.frame.1]),one_mul]

theorem zero (hz : Admissible b Z) (he : Agree ψ T U b) (c : ℝ) (f : Site L → ℝ) :
    P ψ (Screen.smooth Z b (Screen.divided c (T-U))) f f = 0 := by
  unfold P bill
  refine sum_eq_zero fun k _ => sum_eq_zero fun q _ => ?_
  rw [Screen.atom_smooth hz,Opposite.atom_divided,Opposite.atom_sub,Screen.χ]
  rcases le_or_gt (gap (k+q) 0) (18*b) with hu|hu
  · rw [he k q hu,sub_self,mul_zero,mul_zero,mul_zero]
  rw [hz.values.2.2 _ hu,zero_mul,mul_zero]

theorem through (p : Caps L N δ d A h) (hψ : State .hard N ψ)
    (ht : Screen.Limited T 8) (hu : Screen.Limited U 16)
    (he : Agree ψ T U b) (hd : Opposite.radii d b)
    (hl : 1 ≤ b*L) (hlow : d^4 ≤ h) (hhi : h ≤ d*b) (hj : 3 ≤ 4^j*h) :
    |P ψ T 𝑋 𝑋 - P ψ U 𝑋 𝑋| ≤ 24*Seam.omitted ψ N j δ d h b := by
  have hs : Screen.Limited (T-U) 24 := by
    convert Opposite.difference ht hu using 1
    norm_num
  have hz := admissible hd.2.2.1 (by linarith only [hd.small]) hl
  have hx := Seam.remainder hψ (hs.solo (by norm_num)) p.toScales hd hl hlow hhi j hj hz
  rw [Screen.untouched,zero hz he,sub_zero] at hx
  rw [←Opposite.pair_sub,Screen.P_divided (by norm_num : (0:ℝ) < 24),
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 24)]
  exact mul_le_mul_of_nonneg_left hx (by norm_num)

end Meadow
end Moat
