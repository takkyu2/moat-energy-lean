module

public import Mathlib.Geometry.Manifold.PartitionOfUnity

public import Moat.LZSecond

/-! # Smooth compact exhaustion of open sets in finite dimension
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace SmoothCut

open MeasureTheory
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The topological support stays in the open set even for a noncompact
domain. Each point of the domain eventually sees the exact value one. -/
theorem exhaust {s : Set E} (hs : IsOpen s) :
    ∃ φ : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n) ∧
      tsupport (φ n) ⊆ s ∧ ∀ x, φ n x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ x ∈ s, ∀ᶠ n : ℕ in atTop, φ n x = 1 := by
  obtain ⟨g,hg,hc,hb⟩ := hs.exists_contDiff_support_eq (n := ⊤)
  let u (n : ℕ) := {x : E | ‖x‖ < (n:ℝ)+1 ∧ 1 < ((n:ℝ)+1)*g x}
  let t (n : ℕ) := {x : E | ‖x‖ ≤ (n:ℝ) ∧ 2 ≤ ((n:ℝ)+1)*g x}
  have hu (n : ℕ) : IsOpen (u n) :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul hc.continuous))
  have ht (n : ℕ) : IsClosed (t n) :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul hc.continuous))
  have htu (n : ℕ) : t n ⊆ u n := fun x hx =>
    ⟨lt_of_le_of_lt hx.1 (lt_add_one _),lt_of_lt_of_le one_lt_two hx.2⟩
  choose φ hφ hr he ho using fun n => exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) (hu n) (ht n) (htu n)
  refine ⟨φ,fun n => ⟨hφ n,?_,?_,fun x => hr n ⟨x,rfl⟩⟩,fun x hx => ?_⟩
  · change IsCompact (closure (Function.support (φ n)))
    rw [he]
    refine (isCompact_closedBall (0 : E) (n+1)).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ Metric.isClosed_closedBall)
    intro x hx
    simpa only [Metric.mem_closedBall,dist_zero_right] using hx.1.le
  · rw [tsupport,he,←hg]
    refine (closure_minimal (s := u n) (t := {x | 1 ≤ ((n:ℝ)+1)*g x})
      (fun x hx => hx.2.le) (isClosed_le continuous_const (continuous_const.mul hc.continuous))).trans ?_
    intro x hx
    change 1 ≤ ((n:ℝ)+1)*g x at hx
    intro hn
    change g x = 0 at hn
    norm_num [hn] at hx
  · have hpos : 0 < g x := lt_of_le_of_ne (hb ⟨x,rfl⟩).1
      (Ne.symm (show g x ≠ 0 by rw [←hg] at hx; exact hx))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ‖x‖),tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2/g x))] with n hn hm
    exact (ho n x).mp ⟨hn,(div_le_iff₀ hpos).mp (hm.trans (lt_add_one _).le)⟩

end SmoothCut
end Moat
