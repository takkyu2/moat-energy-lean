module

public import Moat.ProfileDomain
public import Moat.SmoothCut

/-! # The open domain of the transfer symmetry (MD1)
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

abbrev Point := Momentum × Momentum × ℝ
abbrev Chart := Momentum × ℝ × ℝ

def flip (x : Point) : Point := (x.1,-x.2.1,moved x.1 x.2.1 x.2.2)
def atArc (e : Arc) (x : Chart) : Point := (x.1,arc e x.2.1,x.2.2)

theorem reverse (D q : Momentum) (t : ℝ) : moved D (-q) (moved D q t) = t := by
  simp [moved,shift,grad]
  ring

theorem flip_flip (x : Point) : flip (flip x) = x := by
  simp [flip,reverse]

theorem flip_smooth : ContDiff ℝ ∞ flip := by
  unfold flip moved shift grad
  fun_prop

theorem atArc_continuous (e : Arc) : Continuous (atArc e) :=
  continuous_fst.prodMk (((continuous_arc e).comp continuous_snd.fst).prodMk continuous_snd.snd)

def domain := {x : Point | x.1 ∈ offAxes ∧ sin x.2.1.1 ≠ 0 ∧ sin x.2.1.2 ≠ 0 ∧
    x.2.2 ≠ 0 ∧ moved x.1 x.2.1 x.2.2 ≠ 0}

theorem domain_open : IsOpen domain := by
  have hm : Continuous (fun x : Point => moved x.1 x.2.1 x.2.2) :=
    flip_smooth.continuous.snd.snd
  exact (offAxes_open.preimage continuous_fst).inter
    ((isOpen_ne_fun (Real.continuous_sin.comp continuous_snd.fst.fst) continuous_const).inter
      ((isOpen_ne_fun (Real.continuous_sin.comp continuous_snd.fst.snd) continuous_const).inter
        ((isOpen_ne_fun continuous_snd.snd continuous_const).inter
          (isOpen_ne_fun hm continuous_const))))

theorem flip_mem {x : Point} (hx : x ∈ domain) : flip x ∈ domain := by
  simpa only [domain,Set.mem_ofPred_eq,flip,Prod.fst_neg,Prod.snd_neg,sin_neg,neg_ne_zero,
    reverse] using And.intro hx.1 (And.intro hx.2.1
      (And.intro hx.2.2.1 (And.intro hx.2.2.2.2 hx.2.2.2.1)))

theorem arc_regular (e : Arc) {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    sin (arc e z).1 ≠ 0 ∧ sin (arc e z).2 ≠ 0 := by
  have h (d : Arc) := abs_pos.mp (J_pos d (Set.Ioo_subset_Ioc_self hz))
  refine ⟨?_,h e⟩
  rcases e with ⟨b,s,t⟩
  have H := h (!b,t,s)
  cases b <;> simpa only [arc,act,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] using H

theorem domain_ae (e : Arc) : ∀ᵐ x ∂fullMeasure, atArc e x ∈ domain := by
  have ho := domain_open.preimage (atArc_continuous e)
  apply (Measure.ae_prod_iff_ae_ae ho.measurableSet).mpr
  filter_upwards [offAxes_ae] with D hD
  apply (Measure.ae_prod_iff_ae_ae
    (ho.preimage (continuous_const (y := D) |>.prodMk continuous_id)).measurableSet).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  filter_upwards [avoid 0,avoid (-shift D (arc e z))] with t ht ht'
  have hr := arc_regular e hz
  exact ⟨hD,hr.1,hr.2,ht,fun h => ht' (eq_neg_of_add_eq_zero_left h)⟩

end Transfer
end Moat
