module

public import Moat.TransferChart
public import Moat.TransferTrim

/-! # The transfer price approaches the reduced second integral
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

theorem charge_limit {d : Momentum → ℝ} (hd : Profile d) :
    ∃ b : ℕ → Point → ℝ, (∀ n, Admissible (b n)) ∧
      Tendsto (fun n => charge d (b n)) atTop (𝓝 (costFunctional d)) := by
  obtain ⟨φ,hφ,he⟩ := SmoothCut.exhaust domain_open
  let b (n : ℕ) (x : Point) := mask (φ n) x * ideal d x
  refine ⟨b,fun n => admissible_trim hd (hφ n).1 (hφ n).2.1 (hφ n).2.2.1,?_⟩
  unfold charge costFunctional
  refine Tendsto.div_const (tendsto_finsetSum _ fun e _ => ?_) _
  obtain ⟨hi,hl⟩ := SmoothCut.tail (bill_integrable hd e)
    (fun n => (mask_smooth (hφ n).1).continuous.comp (atArc_continuous e))
    (fun n x => mask_range (hφ n).2.2.2 _) (mask_limit he e)
  have ht := (tendsto_const_nhds (x := ∫ x, trialChart d e x ∂fullMeasure)).add hl
  rw [add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [← integral_add (hd.test e) (hi n)]
  exact integral_congr_ae (excess d (mask (φ n)) e).symm

theorem near {ε : ℝ} (hε : 0 < ε) : ∃ d b, Profile d ∧ Admissible b ∧
    charge d b < B₂ + ε := by
  obtain ⟨d,hd,_,h⟩ := profile_inf (half_pos hε)
  obtain ⟨b,hb,ht⟩ := charge_limit hd
  have h' : costFunctional d < B₂ + ε := by linarith
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds h')).exists
  exact ⟨d,b n,hd,hb n,hn⟩

end Transfer
end Moat
