module

public import Moat.FluxDual

/-! # Multipliers with two different guarded inputs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Azalea
open Moat.Mirror Moat.Flux Moat.Skein
variable {L : ℕ} [NeZero L] {I J K X E : Type} [Fintype I] [Fintype J] [Fintype K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d B C D a r σ e b : ℝ} {n : ℕ}
    {A : Symbol L J} {F : Symbol L K}
local notation "𝑽" => volume L


def append {Y E : Type} (U : Y → J → E) (T : Y → K → E) (y : Y) : J ⊕ K → E :=
  Sum.elim (U y) (T y)

theorem regular (hu : Regular d B n A) (ht : Regular d D n F) :
    Regular d (B+D) n (append A F) := by
  induction n generalizing A F with
  | zero =>
    rw [Regular] at *
    intro k
    simp only [append,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_add_distrib]
    exact add_le_add (hu k) (ht k)
  | succ n ih =>
    rw [Regular]
    refine ⟨ih hu.down ht.down,?_⟩
    intro v hv
    have he : delta d v (append A F) = append (delta d v A) (delta d v F) := by
      funext x j
      cases j <;> rfl
    rw [he]
    exact ih (hu.diff hv) (ht.diff hv)

theorem build_append (A : Symbol L J) (F : Symbol L K) (U : Input L J E) (T : Input L K E) :
    build (append A F) (append U T) = build A U + build F T := by
  funext x
  simp only [build,Pi.add_apply,Fintype.sum_sum_type,append,Sum.elim_inl,Sum.elim_inr]

omit [NeZero L] in
theorem add_bulk (σ : ℝ) (U T : Site L → Site L → Site L → E) :
    bulk (PairLog.coefficient σ U) + bulk (PairLog.coefficient σ T) =
      bulk (PairLog.coefficient σ (U+T)) := by
  funext x
  simp only [bulk,PairLog.coefficient,PairLog.triple,Pi.add_apply,smul_add]
  abel

theorem raw_append (U : Input L J (Wave X)) (T : Input L K (Wave X)) :
    raw (append U T) = raw U + raw T := by
  simp only [raw,append,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_add_distrib]

variable [Fintype X]
theorem single_append (d : ℝ) (H : Site L → X → ℂ)
    (U : Input L J (Wave X)) (T : Input L K (Wave X)) :
    single d H (append U T) = single d H U + single d H T := by
  simp only [single,append,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_add_distrib]

theorem pair_append (d : ℝ) (H : Site L → X → ℂ)
    (U : Input L J (Wave X)) (T : Input L K (Wave X)) :
    pair d H (append U T) = pair d H U + pair d H T := by
  simp only [Skein.pair,append,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_add_distrib]

end Azalea
end Moat
