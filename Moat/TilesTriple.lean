module

public import Moat.TilesBand
public import Moat.DriftRow
public import Moat.TripleSplit
public import Moat.TripleEnergy

/-! # Identification with the exact trimer diagonal and the bare two-body kernel
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tiles

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
open LZ.Mid Atlas Shear
variable {x a b r t : ℝ} {p q k : Momentum}
set_option exponentiation.threshold 5000
variable {L : ℕ} [NeZero L] {P K : Site L}
local notation "𝑽" => Moat.volume L

open TripleSquare

def mass (w : ℝ) (K : Site L) := w^2 * cost (momentum K)

def bare (P : Site L) (a : ℝ) :=
  (∑ K : Site L, 1/(Duet.band K^2+Duet.band (P-K)^2+a^2)) / 𝑽

theorem bare_eq (h : Represents P (Q-p)) (a : ℝ) :
    bare P a = (∑ K : Site L, Drift.inverseRow p a 0 (land K))/𝑽 := by
  simp only [bare,Drift.inverseRow,Drift.denom,Pi.zero_apply,add_zero,eval_pair h]

theorem trimer (hL : 4 ∣ L) (hp : Represents P p) (w t : ℝ) (ht : Duet.band P = w*t)
    (K : Site L) :
    TripleSquare.legs (Duet.tip L) (TripleSquare.dispersion (mass w)) K P = Drift.total p w t (land K) := by
  have hr := (tip hL).sub hp
  rw [Drift.total,eval_pair hr K,hp.mass,(actual_rep K).mass,(hr.sub (actual_rep K)).mass]
  simp only [TripleSquare.legs,TripleSquare.dispersion,mass,ht,sub_right_comm (Duet.tip L) K P]
  ring

theorem full_eq (hL : 4 ∣ L) (hp : Represents P p) (w t : ℝ) (ht : Duet.band P = w*t)
    (hc : 0 < cost q) :
    TripleSquare.resolvent (Duet.tip L) (TripleSquare.dispersion (mass w)) P =
      (∑ K : Site L, Drift.inverseRow p (w * √(t^2+2*cost q)) (Drift.shiftCost p q w) (land K))/𝑽 := by
  simp only [TripleSquare.resolvent,trimer hL hp w t ht,Drift.total_eq p q w t hc,Drift.inverseRow]

end Tiles
end Moat
