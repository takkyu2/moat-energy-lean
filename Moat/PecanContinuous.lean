module

public import Moat.PecanLimit

/-! # Dependence on the five small parameters fixed by density
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Pecan
open LZ
variable {φ : Momentum → ℝ} {D τ p d ε r a ν κ x η : ℝ}
set_option exponentiation.threshold 5000
set_option maxHeartbeats 2400000

theorem rate_cont (D τ p : ℝ) : Continuous (rate D τ p) := by
  unfold rate front Mint.front Mica.leading
  fun_prop

theorem defect_cont (D p : ℝ) (φ : Momentum → ℝ) :
    Continuous (fun v : ℝ × ℝ => Sage.defect D v.1 v.2 p φ) := by
  unfold Sage.defect Sage.motionError Sage.slide Offset.error
  fun_prop

theorem side_cont (φ : Momentum → ℝ) (D τ p d a : ℝ) :
    Continuous (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      side φ D τ p d v.1 v.2.1 v.2.2.1 a v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2) := by
  have hh := (Lupin.side_cont τ p d).comp (show Continuous
      (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => (v.1,v.2.1,v.2.2.1)) by fun_prop)
  have hg : Continuous (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => gain φ D v.1 v.2.1 p) := by
    have h : Continuous (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
        Sage.defect D v.1 v.2.1 p φ) :=
      (defect_cont D p φ).comp (show Continuous
        (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => (v.1,v.2.1)) by fun_prop)
    unfold gain Lupin.signed
    fun_prop
  have hr : Continuous (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      rest D τ a v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2 v.1 p) := by
    unfold rest Mint.side Hyssop.error
    fun_prop
  exact (hh.add hg).add hr

theorem settle {ι : Type*} {l : Filter ι} {X R W M A : ι → ℝ}
    (hr : rate D τ p 0 < κ)
    (hs : side φ D τ p d ε 0 0 a 0 ν 0 < limit φ + κ)
    (hx : Tendsto X l (𝓝 0)) (hR : Tendsto R l (𝓝 0)) (hw : Tendsto W l (𝓝 0))
    (hm : Tendsto M l (𝓝 0)) (ha : Tendsto A l (𝓝 0)) :
    ∀ᶠ i in l, rate D τ p (A i) ≤ κ ∧
      side φ D τ p d ε (X i) (R i) a (W i) ν (M i) ≤ limit φ + κ := by
  have hh := ((side_cont φ D τ p d a).tendsto (ε,0,0,0,ν,0)).comp
    (tendsto_const_nhds.prodMk_nhds (hx.prodMk_nhds (hR.prodMk_nhds
      (hw.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hm)))))
  filter_upwards [hh.eventually (gt_mem_nhds hs),
    (((rate_cont D τ p).tendsto 0).comp ha).eventually (gt_mem_nhds hr)]
    with i hi hj using ⟨le_of_lt hj,le_of_lt hi⟩

end Pecan
end Moat
