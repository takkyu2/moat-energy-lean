module

public import Moat.TransferDomain
public import Moat.TransferSquare
public import Moat.ProfileDense

/-! # Compact smooth transfer functions respecting the exchange involution
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Transfer

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open scoped ContDiff
open LZ

def ideal (d : Momentum → ℝ) (x : Point) :=
  optimal x.1 x.2.1 x.2.2 (d x.1)

theorem flip_cost (q : Momentum) : cost (-q) = cost q := by
  simp [cost,J]

theorem flip_Z (q : Momentum) (t : ℝ) : Z (-q) t = Z q t := by
  rw [Z,Z,flip_cost]

theorem flip_ideal (d : Momentum → ℝ) (x : Point) : ideal d (flip x) = ideal d x := by
  simp only [ideal,optimal,Zsum,a₁,a₀,flip,flip_cost,flip_Z,reverse]
  ring

theorem cost_at {x : Point} (hx : x ∈ domain) : 0 < cost x.2.1 :=
  mul_pos (by positivity) (abs_pos.mpr hx.2.2.1)

theorem a₀_at {x : Point} (hx : x ∈ domain) : 0 < a₀ x.1 x.2.1 x.2.2 := by
  have h := sq_pos_of_ne_zero hx.2.2.2.1
  unfold a₀
  positivity

theorem smooth_cost {x : Point} (hx : x ∈ domain) :
    ContDiffAt ℝ ∞ (fun z : Point => cost z.2.1) x := by
  have h : ContDiff ℝ ∞ (fun z : Point => sin z.2.1.2) := by fun_prop
  have hu := h.continuous.continuousAt (x := x)
  unfold cost J
  refine contDiffAt_const.mul ?_
  rcases lt_or_gt_of_ne hx.2.2.1 with hn|hp
  · refine h.neg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hu.eventually (gt_mem_nhds hn)] with y hy
    exact abs_of_neg hy
  · refine h.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hu.eventually (lt_mem_nhds hp)] with y hy
    exact abs_of_pos hy

theorem smooth_ideal {d : Momentum → ℝ} (hd : Profile d) {x : Point} (hx : x ∈ domain) :
    ContDiffAt ℝ ∞ (ideal d) x := by
  have h := smooth_cost hx
  have hc := cost_at hx
  have hm : ContDiff ℝ ∞ (fun z : Point => moved z.1 z.2.1 z.2.2) := flip_smooth.snd.snd
  have hh : ContDiffAt ℝ ∞ (fun z : Point => a₁ z.1 z.2.1 z.2.2) x := by
    unfold a₁ a₀
    fun_prop
  have hz (f : Point → ℝ) (hf : ContDiff ℝ ∞ f) :
      ContDiffAt ℝ ∞ (fun z => Z z.2.1 (f z)) x :=
    h.div ((hf.contDiffAt.pow 2).add h) (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hc))
  have hd' := hd.1.comp (contDiff_fst (F := Momentum × ℝ))
  exact ((contDiffAt_const.mul h).mul (((hz _ (contDiff_snd.snd)).add (hz _ hm)).add
    hd'.contDiffAt)).div hh (a₁_pos x.1 hc x.2.2).ne'

end Transfer
end Moat
