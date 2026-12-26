module

public import Moat.TransferTrim

/-! # Integration of compact transfers with an induced contour measure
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

theorem restrict_support {s : Set Point} (hs : IsCompact s)
    {f : Point → ℝ} (hf : ContinuousOn f s) (hz : ∀ x ∉ s, f x = 0) (e : Arc) :
    Integrable (fun x => Contour.density x.2.1 * f (atArc e x)) fullMeasure := by
  let A := Prod.fst '' s
  let B := (fun x : Point => x.2.2) '' s
  let R := A ×ˢ Set.Icc (0:ℝ) 1 ×ˢ B
  let K := R ∩ (atArc e ⁻¹' s)
  have ha := atArc_continuous e
  have hk : IsCompact K :=
    ((hs.image continuous_fst).prod (isCompact_Icc.prod
      (hs.image continuous_snd.snd))).inter_right (hs.isClosed.preimage ha)
  have hρ : ContinuousOn (fun x : Chart => Contour.density x.2.1) K :=
    continuous_density.comp continuous_snd.fst.continuousOn (fun _ h => h.1.2.1)
  have hh : ContinuousOn (fun x => Contour.density x.2.1 * f (atArc e x)) K :=
    hρ.mul (hf.comp ha.continuousOn (fun _ h => h.2))
  have hi := hh.integrableOn_compact (μ := fullMeasure) hk
  refine ((integrable_indicator_iff hk.measurableSet).mpr hi).congr ?_
  have he : ∀ᵐ x ∂fullMeasure, x.2.1 ∈ Set.Ioo (0:ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd (measurable_fst measurableSet_Ioo))).mpr
      (Eventually.of_forall fun _ => chart_inside)
  filter_upwards [he] with x hx
  by_cases h : x ∈ K
  · exact Set.indicator_of_mem h _
  have hn : atArc e x ∉ s := fun u =>
    h ⟨⟨⟨atArc e x,u,rfl⟩,Set.Ioo_subset_Icc_self hx,⟨atArc e x,u,rfl⟩⟩,u⟩
  rw [Set.indicator_of_notMem h,hz _ hn,mul_zero]

def changeRaw (d : Momentum → ℝ) (b : Point → ℝ) (x : Point) :=
  raw x.1 x.2.1 x.2.2 (d x.1) (b x) - raw x.1 x.2.1 x.2.2 (d x.1) 0

theorem changed {d : Momentum → ℝ} {b : Point → ℝ} (hd : Profile d) (hb : Admissible b)
    (e : Arc) : Integrable (fun x => Contour.density x.2.1 * changeRaw d b (atArc e x))
      fullMeasure := by
  refine restrict_support hb.2.1 ?_ ?_ e
  · have hD := hd.1.continuous
    have hB := hb.1.continuous
    have h₀ : ∀ x ∈ tsupport b, a₀ x.1 x.2.1 x.2.2 ≠ 0 :=
      fun _ hx => (a₀_at (hb.2.2.1 hx)).ne'
    have hc : ∀ x ∈ tsupport b, 0 < cost x.2.1 := fun _ hx => cost_at (hb.2.2.1 hx)
    have hc' : Continuous (fun x : Point => cost x.2.1) := continuous_cost.comp continuous_snd.fst
    have hm : Continuous (fun x : Point => moved x.1 x.2.1 x.2.2) := flip_smooth.continuous.snd.snd
    have he (g : Point → ℝ) (hg : Continuous g) :
        ContinuousOn (fun x => Z x.2.1 (g x)) (tsupport b) :=
      hc'.continuousOn.div ((hg.pow 2).add hc').continuousOn
        (fun x hx => (add_pos_of_nonneg_of_pos (sq_nonneg _) (hc x hx)).ne')
    have h₁ := he _ hm
    have h₂ := he _ continuous_snd.snd
    have hh : Continuous (fun x : Point => a₀ x.1 x.2.1 x.2.2) := by
      unfold a₀
      fun_prop
    have hp : ∀ x ∈ tsupport b, 2*cost x.2.1 ≠ 0 := fun x hx => by
      have := hc x hx
      positivity
    have hr (u : Point → ℝ) (hu : Continuous u) :
        ContinuousOn (fun x => raw x.1 x.2.1 x.2.2 (d x.1) (u x)) (tsupport b) := by
      have hZ := (h₂.add h₁).add (hD.comp continuous_fst).continuousOn
      exact ((((hZ.sub hu.continuousOn).pow 2).sub ((h₂.pow 2).add (h₁.pow 2))).div
        hh.continuousOn h₀).add ((hu.continuousOn.pow 2).div
          (continuous_const.mul hc').continuousOn hp)
    exact (hr b hB).sub (hr (fun _ => 0) continuous_const)
  · intro x hx
    simp [changeRaw,image_eq_zero_of_notMem_tsupport hx]

end Transfer
end Moat
