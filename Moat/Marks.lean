module

public import Moat.PairKernel

/-! # Contractive test families and the scalar normal and commutator costs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spectral
open Moat.Dual

variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]

abbrev Family (L : ℕ) (I J : Type) := Site L → I → J → Module.End ℂ (Wave (Bool × Site L))

def Free (T : Family L I J) : Prop :=
  Bound T 1 ∧ ∀ x i j (f : Site L → ℂ) φ,
    lower (Color.paint (Color.flat Bool) false f) (T x i j φ) =
      T x i j (lower (Color.paint (Color.flat Bool) false f) φ)

def Solo (T : Tag L) : Prop :=
  Free (fun x (_ _ : Unit) => T x)

variable {T : Family L I J} {ψ : Wave (Site L)}

theorem Free.flip (h : Free T) : Free (fun x j i => T x i j) := by
  refine ⟨fun x φ => ?_,fun x j i => h.2 x i j⟩
  rw [sum_comm]
  exact h.1 x φ

theorem Free.solo (h : Free T) (i : I) (j : J) : Solo (fun x => T x i j) := by
  refine ⟨fun x φ => ?_,fun x _ _ => h.2 x i j⟩
  simp only [Fintype.sum_unique]
  exact ((single_le_sum (f := fun j => ‖T x i j φ‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, ‖T x i j φ‖^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))).trans (h.1 x φ)

theorem Free.probe_le (h : Free T) (hu : ‖ψ‖ = 1)
    (f : I → Site L → ℝ) (g : J → Site L → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hg : ∀ x, RowBound (packets g x) a) :
    (∑ i, ∑ j, bill (atom ψ (fun x => T x i j)) (rank (f i) (g j)))^2 ≤
    (∑ i, mass ψ (f i)) * (2*a*volume L + ∑ j, mass ψ (g j)) := by
  have hc : Separate T (copy false (packets g)) :=
    fun x i j l => h.2 x i j (packets g x l)
  have he := colored_bound false h.1 hc hu (packets f) ha hg
  simpa only [probe_eq,packet_D,Fintype.card_bool,card_site,Nat.cast_ofNat,Nat.cast_pow,
    one_mul,mul_one,volume] using he

theorem Solo.rank_le {T : Tag L} (h : Solo T) (hu : ‖ψ‖ = 1) (f g : Site L → ℝ) :
    (bill (atom ψ T) (rank f g))^2 ≤ mass ψ f * (2*area g + mass ψ g) := by
  have ha := div_nonneg (area_nonneg g) (volume_pos L).le
  have hb (x : Site L) : RowBound (packets (fun _ : Unit => g) x) (area g / volume L) := by
    intro i
    simpa only [Fintype.sum_unique,packets,overlap_self,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (weight_nonneg _)] using packet_weight g x
  have he := Free.probe_le h hu (fun _ : Unit => f) _ ha hb
  simpa only [Fintype.sum_unique,mul_assoc,div_mul_cancel₀ _ (volume_pos L).ne'] using he

end Spectral
end Moat
