module

public import Moat.SeamCost

/-! # End-to-end estimate for the omitted part of a filtered measurement
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Seam
open Moat.Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l P Q : Site L} {d r t h u v x y z : ℝ}


open Moat.Spectral Moat.Dual Moat.Cloud Moat.Record
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion}
    {Z Y : Finset (Site L)} {T U : Tag L}
    {a b : ℝ} {f m : Site L → ℝ}

variable {δ : ℝ}


def omitted (ψ : Wave (Site L)) (N j : ℕ) (δ d h r : ℝ) :=
  100*(missed ψ N δ h + 32000*toll ψ N d h + 36*cost ψ (d^2)) +
    residualCost ψ N j d h r

theorem remainder (hψ : State .hard N ψ) (hm : Solo T) (hs : Scales L N δ d h)
    (hd : radii d r) (hR : 1 ≤ r*L) (hhd : d^4 ≤ h) (hhr : h ≤ d*r)
    (j : ℕ) (hj : 3 ≤ 4^j*h) (hz : Admissible r Z) :
    |Screen.untouched ψ T Z r (innerCut L d h)| ≤ omitted ψ N j δ d h r := by
  obtain ⟨R,Y,hr,hr',hy,he⟩ := enlarge hψ hm hd hs.low hs.fine hR (hs.count.trans
    (mul_le_mul_of_nonneg_right hs.lt (volume_pos _).le)) hhd hhr j hj hz
  have hd' : d ≤ 1/1000 := by linarith only [hs.small]
  have ht := (pass_bound hm hs.pos hd' hs.grid).solo (by norm_num)
  have ha := mul_le_mul_of_nonneg_left
    (parallel hψ ht hs (tagged hs.pos hd' ψ T 100)) (by norm_num : (0:ℝ) ≤ 100)
  have hp : |Screen.untouched ψ T Y R (innerCut L d h)| ≤
      100*(missed ψ N δ h + 32000*toll ψ N d h + 36*cost ψ (d^2)) := by
    rw [split hs.pos hs.small hs.sq hy hr hr',measurement,Screen.P_divided
      (by norm_num : (0:ℝ) < 100),abs_mul]
    simpa only [abs_of_pos (by norm_num : (0:ℝ) < 100),measurement] using ha
  unfold Screen.untouched at hp ⊢
  unfold measurement at he
  rw [omitted]
  exact (abs_sub_le _ (Record.P ψ (Screen.smooth Y R T) (innerCut L d h) (innerCut L d h)) _).trans
    (add_le_add hp he)

end Seam
end Moat
