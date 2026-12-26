module

public import Moat.TransferSupport
public import Moat.TransferLimit

/-! # Variational characterization of the second coefficient by smooth transfers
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

theorem raw_integrable {d : Momentum → ℝ} {b : Point → ℝ} (hd : Profile d)
    (hb : Admissible b) (e : Arc) : Integrable (rawChart d b e) fullMeasure := by
  refine ((zero_integrable hd e).add (changed hd hb e)).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply,rawChart,changeRaw,atArc,Pi.zero_apply,mul_sub,add_sub_cancel]

theorem sharp {ε : ℝ} (hε : 0 < ε) :
    ∃ d b, Profile d ∧ Admissible b ∧ B₂ ≤ charge d b ∧ charge d b < B₂ + ε := by
  obtain ⟨d,b,hd,hb,h⟩ := near hε
  exact ⟨d,b,hd,hb,lower hd (raw_integrable hd hb),h⟩

/-- Two simultaneous smooth variations, with the full symmetry of (MD1).
The subtraction in the integral is made before either improper integral. -/
theorem infimum :
    IsGLB {c : ℝ | ∃ d b, Profile d ∧ Admissible b ∧ charge d b = c} B₂ := by
  constructor
  · rintro _ ⟨d,b,hd,hb,rfl⟩
    exact lower hd (raw_integrable hd hb)
  · intro c hc
    by_contra! h
    obtain ⟨d,b,hd,hb,he⟩ := near (sub_pos.mpr h)
    linarith [show c ≤ charge d b from hc ⟨d,b,hd,hb,rfl⟩]

end Transfer
end Moat
