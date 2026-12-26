module

public import Moat.MallowLimit

/-! # Continuity at zero density in the inverse logarithmic scale
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mallow
open LZ
variable {φ : Momentum → ℝ} {β : Transfer.Point → ℝ}
    {D R a a₀ τ p d ε x h w ν μ δ₀ τ₀ y r κ η : ℝ}
set_option exponentiation.threshold 5000
set_option maxHeartbeats 3000000

theorem rate_cont (D R a τ p : ℝ) : Continuous (rate D R a τ p) :=
  (Pecan.rate_cont D τ p).add continuous_const

theorem side_cont (φ : Momentum → ℝ) (D R τ p d a δ₀ τ₀ : ℝ) :
    Continuous (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      side φ D R τ p d v.1 v.2.1 v.2.2.1 a v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2 δ₀ τ₀) := by
  refine ((Pecan.side_cont φ D τ p d a).add ?_).add ?_
  · unfold Aloe.side Aloe.main Aloe.tail Hyssop.error
    fun_prop
  unfold extra Poppy.loss Poppy.drift Sage.slide Cotton.small
  fun_prop

theorem drift_cont (D R p a₀ δ₀ τ₀ : ℝ) :
    Continuous (fun v : ℝ × ℝ => drift D R p a₀ δ₀ τ₀ v.1⁻¹ v.2) := by
  simp only [drift,Lotus.loss,div_eq_mul_inv,←inv_pow,inv_inv]
  fun_prop

theorem along (φ : Momentum → ℝ) (β : Transfer.Point → ℝ)
    (D R τ p d a a₀ : ℝ) :
    Continuous (fun t : ℝ => fee φ β D R τ p d t 0 0 a 0 t 0 0 0 a₀ 0 1) := by
  have hh := (side_cont φ D R τ p d a 0 0).comp (show Continuous
    (fun t : ℝ => (t,(0:ℝ),(0:ℝ),(0:ℝ),t,(0:ℝ))) by fun_prop)
  exact (hh.add continuous_const).add continuous_const

theorem settle {ι : Type*} {l : Filter ι} {X H W M A Y S : ι → ℝ}
    (hr : rate D R a τ p 0 < κ)
    (hs : fee φ β D R τ p d ε 0 0 a 0 ν 0 δ₀ τ₀ a₀ 0 1 < limit φ β + κ)
    (hx : Tendsto X l (𝓝 0)) (hh : Tendsto H l (𝓝 0)) (hw : Tendsto W l (𝓝 0))
    (hm : Tendsto M l (𝓝 0)) (ha : Tendsto A l (𝓝 0))
    (hy : Tendsto Y l atTop) (ht : Tendsto S l (𝓝 1)) :
    ∀ᶠ i in l, rate D R a τ p (A i) ≤ κ ∧
      fee φ β D R τ p d ε (X i) (H i) a (W i) ν (M i) δ₀ τ₀ a₀ (Y i) (S i) ≤ limit φ β + κ := by
  have hi := ((side_cont φ D R τ p d a δ₀ τ₀).tendsto (ε,0,0,0,ν,0)).comp
    (tendsto_const_nhds.prodMk_nhds (hx.prodMk_nhds (hh.prodMk_nhds
      (hw.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hm)))))
  have h₁ := ((drift_cont D R p a₀ δ₀ τ₀).tendsto (0,1)).comp
    ((tendsto_inv_atTop_zero.comp hy).prodMk_nhds ht)
  have h₂ : Continuous (fun x : ℝ => (Peony.gain φ β +
      Offset.error x (p^6) (1/p) (Peony.chart φ β))/8) := by unfold Offset.error;fun_prop
  have h₃ := (hi.add ((h₂.tendsto 0).comp hx)).add h₁
  simp only [Function.comp_def,inv_inv,inv_zero] at h₃
  filter_upwards [h₃.eventually (gt_mem_nhds hs),
    (((rate_cont D R a τ p).tendsto 0).comp ha).eventually (gt_mem_nhds hr)]
    with i hi hj using ⟨le_of_lt hj,le_of_lt hi⟩

end Mallow
end Moat
