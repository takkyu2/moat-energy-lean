module

public import Moat.SliceSchwarz
public import Moat.SliceCost

/-! # Lifting weighted Schwarz estimates to a diagonal row
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Slice
open FourLeg
variable {L : ℕ} [NeZero L] {Q P k l p q x y z u : Site L}
    {t a b c d ε C H r w h : ℝ} {T U : Duet.Kernel L} {f g : Site L → ℝ}
    {A B F G W : Array4 L ℝ} {s : Finset (Site L)}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
theorem face_weight
    (hs : ∀ p q : Site L, ∃ s : Finset (Site L),
      (∀ k, A k (rest Q k p q) p q ≠ 0 → k ∈ s ∧ W k (rest Q k p q) p q ≠ 0) ∧
      (∑ k ∈ s, 1/(W k (rest Q k p q) p q)^2) ≤ C*𝑽) :
    Duet.second (face Q A) ≤ C * cost Q W A := by
  have he (p q : Site L) : face Q A p q^2 ≤ C*𝑽 *
      ∑ k, W k (rest Q k p q) p q ^ 2 * A k (rest Q k p q) p q ^ 2 := by
    obtain ⟨s,hl,hu⟩ := hs p q
    rw [face_alt]
    exact weighted (s:=s) (g:=fun k => W k (rest Q k p q) p q) hl hu
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => sum_le_sum fun p _ => he p q)
    (sq_nonneg 𝑽)).trans_eq ?_
  rw [cost,←scan_ab]
  simp only [ab,scan,←mul_sum]
  ring

theorem face_area (hA : ∀ k l p q, k+l+p+q = Q → A k l p q ≠ 0 → k ∈ s)
    (hs : (s.card:ℝ) ≤ C*𝑽) : Duet.second (face Q A) ≤ C*total Q A := by
  apply face_weight
  intro p q
  refine ⟨s,fun k hk => ⟨hA k _ _ _ (by unfold rest;abel) hk,one_ne_zero⟩,?_⟩
  simpa [unit] using hs

theorem face_other (hA : ∀ k l p q, k+l+p+q = Q → A k l p q ≠ 0 → l ∈ s)
    (hs : (s.card:ℝ) ≤ C*𝑽) : Duet.second (face Q A) ≤ C*total Q A := by
  rw [←face_ab,←total_ab]
  exact face_area (fun k l p q he => hA l k p q (by rw [add_comm l];exact he)) hs

end Slice
end Moat
