module

public import Moat.TransferChart

/-! # The two diagonal shifts have equal integrals
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Balance

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
variable {a b t : ℝ} {q : Momentum}

abbrev Chart := Momentum × ℝ × ℝ
def reflect (e : Arc) (x : Chart) : Chart :=
  (-x.1,x.2.1,moved x.1 (arc e x.2.1) x.2.2)

attribute [local instance] LZ.plane_haar

theorem reflect_preserving (e : Arc) : MeasurePreserving (reflect e) fullMeasure fullMeasure := by
  have hm := measurePreserving_prodAssoc (𝕍 : Measure Momentum) lineMeasure (𝕍 : Measure ℝ)
  have hn := (Measure.measurePreserving_neg (𝕍 : Measure Momentum)).prod (MeasurePreserving.id lineMeasure)
  let f : Momentum × ℝ → ℝ → ℝ := fun x t => moved x.1 (arc e x.2) t
  have hf : ∀ x, Measure.map (f x) 𝕍 = (𝕍 : Measure ℝ) :=
    fun x => (measurePreserving_add_right 𝕍 (shift x.1 (arc e x.2))).map_eq
  have he := hn.skew_product (g := f) (μc := 𝕍)
    (by have ha := (continuous_arc e).measurable;unfold f Function.uncurry moved shift grad;fun_prop)
    (Eventually.of_forall hf)
  exact hm.comp (he.comp hm.symm)

theorem reverse (D q : Momentum) (t : ℝ) : moved (-D) q (moved D q t) = t := by
  simp [moved,shift]
  ring

theorem reflect_penalty (e : Arc) (x : Chart) : penaltyChart e (reflect e x) = penaltyChart e x := by
  simp only [penaltyChart,reflect,penalty,a₁,a₀,Prod.fst_neg,neg_sq,reverse]
  ring_nf

end Balance
end Moat
