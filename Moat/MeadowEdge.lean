module

public import Moat.MeadowFlat

/-! # A narrow diagonal read by one common total momentum filter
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


structure Region (L N j : ℕ) (δ d A h r s : ℝ) : Prop extends Caps L N δ d A h where
  lower : d^4 ≤ h
  upper : h ≤ d*(r/8)
  mesh : 1 ≤ r/8*L
  depth_le : h ≤ r
  span : r ≤ s
  close : s ≤ d
  reach : 3 ≤ 4^j*h
  last : 4^j*h ≤ 12

omit [NeZero L] in
theorem Region.radii (p : Region L N j δ d A h r s) : Opposite.radii d (r/8) :=
  ⟨p.toScales.pos,p.small,by linarith only [p.low,p.depth_le],
    by linarith only [p.span,p.close,p.toScales.pos]⟩

def chargeAt (ψ : Wave (Site L)) (N j : ℕ) (δ d h r : ℝ) :=
  24*Seam.omitted ψ N j δ d h (r/8) + 16*Bridge.shellCost ψ N δ d h r

theorem edge (p : Region L N j δ d A h r s) (hψ : State .hard N ψ)
    (ht : Screen.Limited T 8) (hu : Screen.Limited U 16)
    (he : Agree ψ T U (r/8)) (hc : Bridge.Centered ψ U s) :
    |P ψ T 𝑋 𝑋 + P ψ U (outerCut L d r) (outerCut L d r)| ≤ chargeAt ψ N j δ d h r := by
  have hf := through p.toCaps hψ ht hu he p.radii p.mesh p.lower p.upper p.reach
  have hd : Bridge.Centered ψ (Screen.divided 16 U) s := by
    intro k q hx
    rw [Opposite.atom_divided] at hx
    exact hc k q (right_ne_zero_of_mul hx)
  have hg := Bridge.paired_squares hψ (hu.solo (by norm_num)) p.toScales hd p.close
    p.depth_le p.span (p.few.trans (mul_le_mul_of_nonneg_right p.depth_le (volume_pos L).le))
  unfold Opposite.measurement at hg
  have hx : |P ψ U 𝑋 𝑋+P ψ U (outerCut L d r) (outerCut L d r)| ≤
      16*Bridge.shellCost ψ N δ d h r := by
    rw [Screen.P_divided (by norm_num : (0:ℝ) < 16) ψ U 𝑋,
      Screen.P_divided (by norm_num : (0:ℝ) < 16) ψ U (outerCut L d r),←mul_add,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 16)]
    exact mul_le_mul_of_nonneg_left hg (by norm_num)
  rw [chargeAt,abs_le]
  constructor <;> linarith only [abs_le.mp hx,abs_le.mp hf]

end Meadow
end Moat
