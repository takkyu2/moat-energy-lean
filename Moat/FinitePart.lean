module

public import Moat.AreaError

/-! # Exact finite part and logarithmic bound from the two area estimates
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

local notation "𝕍" => MeasureTheory.volume

def Rform (q : Momentum) :=
  (MeasureTheory.volume.real zone / 64 + tail q + (4*π*log 8 - 2*π)/J q) / (2*π)^2

variable {q : Momentum} {a : ℝ}

theorem integral_layers_main (hj : 0 < J q) (hi : IntegrableOn (distortion q) (Set.Ioc 0 8))
    (ha : 0 < a) (hb : a ≤ 8) :
    (∫ s in Set.Icc a (8:ℝ), area q s * (2/s^3)) =
      (∫ s in Set.Ioc a 8, distortion q s) + 4*π/J q * log (8/a) := by
  rw [integral_Icc_eq_integral_Ioc,←log_integral ha hb,←integral_const_mul,
    ← integral_add (hi.mono_set (Set.Ioc_subset_Ioc_left ha.le)) ((inv_integrable ha).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have hp := ha.trans hs.1
  dsimp [distortion]
  field_simp
  ring

theorem finitePart_eq (hj : 0 < J q) (hi : IntegrableOn (distortion q) (Set.Ioc 0 8))
    (ha : 0 < a) (hb : a ≤ 8) :
    finitePart q a - Rform q =
      (-(∫ s in Set.Ioc 0 a, distortion q s) - (area q a - 2*π*a^2/J q)/a^2) / (2*π)^2 := by
  rw [finitePart,cutoff_integral q ha hb,integral_layers_main hj hi ha hb,
    Rform,tail_split hi ha.le hb,log_div (by norm_num) ha.ne',one_div,log_inv]
  field_simp
  ring

theorem finitePart_error (hs : SharpArea q) (hw : WideArea q) (hj : 0 < J q)
    (ha : 0 < a) (ht : a ≤ tiny q) :
    ‖finitePart q a - Rform q‖ ≤ (3*areaC / ((J q)^3 * (2*π)^2)) * a := by
  rw [finitePart_eq hj (distortion_integrable hs hw hj) ha (ht.trans (tiny_le q)),
    Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (2*π))]
  have h₁ := distortion_integral_here hs ha.le ht
  have h₂ := hs a ha ht
  rw [←abs_neg] at h₁
  have h₃ := div_le_div_of_nonneg_right h₂ (sq_nonneg a)
  rw [←abs_of_nonneg (sq_nonneg a),←abs_div,abs_of_nonneg (sq_nonneg a)] at h₃
  apply (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h₁ h₃)) (sq_nonneg _)).trans
  exact le_of_eq (by field_simp; ring)

theorem finitePart_limit (hs : SharpArea q) (hw : WideArea q) (hj : 0 < J q) :
    Tendsto (finitePart q) (𝓝[>] 0) (𝓝 (Rform q)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun a => (3*areaC / ((J q)^3 * (2*π)^2)) * a)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (tiny_pos hj))] with a ha ht
    exact finitePart_error hs hw hj ha (le_of_lt ht)
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (tendsto_id.const_mul (3*areaC / ((J q)^3 * (2*π)^2)) : Tendsto _ (𝓝 (0:ℝ)) _))

theorem R_eq (hs : SharpArea q) (hw : WideArea q) (hj : 0 < J q) : R q = Rform q :=
  (finitePart_limit hs hw hj).limUnder_eq

def residualC :=
  (|MeasureTheory.volume.real zone / 64| + |4*π*log 8 - 2*π| +
    (2 + 4*areaC*(|log 8| + |log areaC| + 2))) / (2*π)^2

theorem residualC_pos : 0 < residualC := by
  have := areaC_pos
  unfold residualC
  positivity

theorem R_bound (hs : SharpArea q) (hw : WideArea q) (hj : 0 < J q) :
    |R q| ≤ residualC * (1 + |log (J q)|) / J q := by
  let V := MeasureTheory.volume.real zone / 64
  let b := 4*π*log 8 - 2*π
  have h₁ : |V| * J q ≤ |V| := mul_le_of_le_one_right (abs_nonneg _) (J_le q)
  have h₂ : |tail q| * J q ≤ 2 + 4*areaC*(|log 8|+|log areaC|+2*|log (J q)|) := by
    have := areaC_pos
    refine ((le_div_iff₀ hj).mp (tail_bound hs hw hj)).trans ?_
    gcongr <;> exact le_abs_self _
  have h₃ : |b/J q| * J q = |b| := by rw [abs_div,abs_of_pos hj,div_mul_cancel₀ _ hj.ne']
  have h₄ : |V + tail q + b/J q| * J q ≤
      |V| + |b| + (2 + 4*areaC*(|log 8|+|log areaC|+2*|log (J q)|)) := by
    apply (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add_left (abs_add_le _ _) _)) hj.le).trans
    linarith
  rw [R_eq hs hw hj,Rform,abs_div,abs_of_nonneg (sq_nonneg (2*π)),le_div_iff₀ hj,residualC,
    div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right (by positivity)]
  apply h₄.trans
  have hm : 0 ≤ |V| + |b| + (2 + 4*areaC*(|log 8|+|log areaC|)) := by
    have := areaC_pos
    positivity
  have hp := mul_nonneg hm (abs_nonneg (log (J q)))
  dsimp [V,b] at *
  linarith [areaC_pos]

end LZ
end Moat
