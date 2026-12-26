module

public import Moat.LZRows

/-! # Linear changes of variables with their Lebesgue Jacobians
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

local notation "𝕍" => MeasureTheory.volume

section
variable {X Y U V : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace U] [MeasureSpace V]
  {a b : ℝ} {f : X → Y} {g : U → V}

abbrev Scales (f : X → Y) (a : ℝ) :=
  MeasurePreserving f 𝕍 (ENNReal.ofReal a • 𝕍)

theorem scales_prod [SigmaFinite (𝕍 : Measure X)] [SigmaFinite (𝕍 : Measure U)]
    [SigmaFinite (𝕍 : Measure V)] (ha : 0 ≤ a) (hf : Scales f a) (hg : Scales g b) :
    Scales (Prod.map f g) (a*b) := by
  have h := MeasurePreserving.prod hf hg
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    ←ENNReal.ofReal_mul ha] at h
  exact h

theorem scales_comp {k : Y → U} (ha : 0 ≤ a) (hf : Scales f a) (hk : Scales k b) :
    Scales (k ∘ f) (a*b) := by
  have h := (hk.smul_measure (ENNReal.ofReal a)).comp hf
  rw [smul_smul,← ENNReal.ofReal_mul ha] at h
  exact h

theorem scales_integral {φ : Y → ℝ} (ha : 0 ≤ a) (hf : Scales f a)
    (hφ : Integrable φ) :
    Integrable (fun x => φ (f x)) ∧ (∫ x, φ (f x)) = a * (∫ y, φ y) := by
  have hi : Integrable φ (ENNReal.ofReal a • 𝕍) :=
    hφ.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hf.integrable_comp_of_integrable hi,?_⟩
  rw [← integral_map hf.measurable.aemeasurable (by rw [hf.map_eq]; exact hi.aestronglyMeasurable),
    hf.map_eq,integral_smul_measure,ENNReal.toReal_ofReal ha,smul_eq_mul]

theorem mp_swap {μ : Measure X} {ν : Measure U} [SFinite μ] [SFinite ν] :
    MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) :=
  ⟨measurable_swap,Measure.prod_swap⟩
end

theorem scales_mul {a : ℝ} (h : a ≠ 0) : Scales (fun x => a*x) |a⁻¹| :=
  ⟨by fun_prop,Real.map_volume_mul_left h⟩

theorem scales_div {a : ℝ} (h : 0 < a) : Scales (fun x => x/a) a := by
  simpa only [inv_inv,abs_of_pos h,div_eq_inv_mul] using scales_mul (inv_ne_zero h.ne')

abbrev Triple := Momentum × ℝ
abbrev lineMeasure : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioo 0 1)

theorem move_first :
    MeasurePreserving (fun x : ℝ × Triple => (x.2.1,x.1,x.2.2))
      (lineMeasure.prod 𝕍) fullMeasure := by
  have h := (measurePreserving_prodAssoc (𝕍 : Measure Momentum) lineMeasure (𝕍 : Measure ℝ)).comp
    ((mp_swap (μ := lineMeasure) (ν := (𝕍 : Measure Momentum))).prod
      (MeasurePreserving.id (𝕍 : Measure ℝ)))
  exact h.comp (measurePreserving_prodAssoc lineMeasure (𝕍 : Measure Momentum)
    (𝕍 : Measure ℝ)).symm

theorem move_last :
    MeasurePreserving (fun x : Triple => ((x.1.1,x.2),x.1.2)) 𝕍 𝕍 := by
  have h := measurePreserving_prodAssoc (𝕍 : Measure ℝ) (𝕍 : Measure ℝ) (𝕍 : Measure ℝ)
  exact h.symm.comp (((MeasurePreserving.id (𝕍 : Measure ℝ)).prod mp_swap).comp h)

def normalMap (q : Momentum) (x : Triple) : Triple :=
  ((x.1.1,x.2),moved x.1 q x.2)

theorem scales_translate {b : ℝ} (h : b ≠ 0) (r a : ℝ) :
    Scales (fun x => a + (r + b*x)) |b⁻¹| :=
  (measurePreserving_add_left _ _).comp ((measurePreserving_add_left _ _).comp (scales_mul h))

theorem scales_normal {q : Momentum} (h : 0 < J q) :
    Scales (normalMap q) (1 / J q) := by
  have hy : (grad q).2 ≠ 0 := neg_ne_zero.mpr (abs_pos.mp h)
  let f : Momentum → ℝ → ℝ := fun x y => x.2 + ((grad q).1*x.1 + (grad q).2*y)
  have hf : ∀ x, Measure.map (f x) 𝕍 = ENNReal.ofReal (1 / J q) • 𝕍 := by
    intro x
    simpa only [f,abs_inv,grad,abs_neg,J,one_div] using (scales_translate hy
      ((grad q).1*x.1) x.2).map_eq
  have h₁ := (MeasurePreserving.id (𝕍 : Measure Momentum)).skew_product
    (g := f) (μc := 𝕍) (by unfold f Function.uncurry; fun_prop) (Eventually.of_forall hf)
  rw [Measure.prod_smul_right] at h₁
  exact h₁.comp move_last

def normalized (q : Momentum) (x : Triple) : Triple :=
  ((x.1.1 / √(cost q),x.2 / √(cost q)),moved x.1 q x.2 / √(cost q))

theorem scales_normalized {q : Momentum} (h : 0 < J q) :
    Scales (normalized q) (1 / J q * (√(cost q)^3)) := by
  have hc : 0 < cost q := mul_pos (by positivity) h
  have hr := sqrt_pos.mpr hc
  have hi := scales_div hr
  have hn := scales_prod (mul_nonneg hr.le hr.le) (scales_prod hr.le hi hi) hi
  rw [show √(cost q) * √(cost q) * √(cost q) = √(cost q)^3 by ring] at hn
  exact scales_comp (by positivity) (scales_normal h) hn

def axisMap (q D : Momentum) : Momentum :=
  (D.1 / √(J q), √(J q) * D.2)

theorem axis_preserving {q : Momentum} (h : 0 < J q) : MeasurePreserving (axisMap q) 𝕍 𝕍 := by
  have hr := sqrt_pos.mpr h
  have hi := scales_prod hr.le (scales_div hr) (scales_mul hr.ne')
  unfold Scales at hi
  rw [abs_of_pos (by positivity),mul_inv_cancel₀ hr.ne',ENNReal.ofReal_one,one_smul] at hi
  exact hi

end LZ
end Moat
