module

public import Moat.EdgeMask

/-! # Smoothing the common radial support well outside the final cuts
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace EdgeMask
open MeasureTheory Moat.Contour Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k q : Site L} {e : Arc}
    {α δ ε η A B C d ρ w a b c r t x y z u v : ℝ}
open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.Cloud
variable {m f μ : Site L → ℝ} {o : Bool} {Z Y W : Finset (Site L)}
    {s D R : ℝ}

def radial (Z : Finset (Site L)) (d : ℝ) := soften Z (Cloud.base (shell L (d/2))) 2

theorem radial_unit (Z : Finset (Site L)) (d : ℝ) : UnitMask (radial Z d) :=
  soften_unit _ (base_unit _) _

theorem radius_outer (h : Pane.Frame (d/16) Z) (j : ℕ)
    (hk : soften Z (Cloud.base (shell L (d/2))) j k ≠ 0) :
    height k ≤ d/2 + 2*j*(d/16) := by
  induction j generalizing k with
  | zero =>
    have hx : k ∈ shell L (d/2) := by_contra fun hn => hk (by simp [soften,Cloud.base,hn])
    simpa [height] using mem_shell.mp hx
  | succ j ih =>
    rw [soften,Cloud.avg,div_eq_mul_inv] at hk
    obtain ⟨z,hz,hz'⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hk)
    push_cast
    linarith only [ih hz',change_g k (k-z),gap_comm k (k-z),gap_back k z,
      (mem_filter.mp (h.admissible.2.2.1 hz)).2]

theorem radius_inner (h : Pane.Frame (d/16) Z) (j : ℕ)
    (hk : height k + 2*j*(d/16) ≤ d/2) :
    soften Z (Cloud.base (shell L (d/2))) j k = 1 := by
  induction j generalizing k with
  | zero => exact ite_eq_left (mem_shell.mpr (by simpa [height] using hk) : k ∈ shell L (d/2))
  | succ j ih =>
    rw [soften,Cloud.avg,div_eq_iff h.pos.ne',one_mul]
    conv => rhs;rw [←mul_one (Z.card:ℝ),←nsmul_eq_mul,←sum_const]
    apply sum_congr rfl
    intro z hz
    apply ih
    push_cast at hk
    linarith only [hk,change_g (k-z) k,gap_back k z,(mem_filter.mp (h.admissible.2.2.1 hz)).2]

theorem inner (h : Pane.Frame (d/16) Z) (hk : height k ≤ d/4) :
    radial Z d k = 1 :=
  radius_inner h 2 (by push_cast;linarith)

theorem outer (h : Pane.Frame (d/16) Z) (hk : d ≤ height k) :
    radial Z d k = 0 := by
  by_contra hn
  have hi := radius_outer h 2 hn
  push_cast at hi
  linarith only [h.1,hk,hi]

def smoothCost : ℝ := 256*16384

theorem smoothCost_pos : 0 < smoothCost := by unfold smoothCost; positivity

theorem smooth (h : Pane.Frame (d/16) Z) :
    Jet.Smooth d smoothCost (fun _ => True) (radial Z d) := by
  have hd : 0 < d := by linarith only [h.1]
  have he : Jet.Smooth (d/16) 16384 (fun _ => True) (radial Z d) := by
    have ht := Plateau.regular h h.1 le_rfl (shell L (d/2)) 0 0
    simpa only [sub_zero,show 0+2=(2:ℕ) from rfl,radial] using ht
  refine ⟨smoothCost_pos.le,fun k hk =>
    (he.size k hk).trans (by norm_num [smoothCost]),?_,?_⟩
  · intro k q hk hq
    refine (he.lip k q hk hq).trans ?_
    rw [smoothCost,div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [gap_nonneg k q]) hd.le
  · intro k hk
    exact (he.cross k hk).trans_eq (by rw [smoothCost];ring)

end EdgeMask
end Moat
