module

public import Moat.NettleEnergy

/-! # Selection of a normalized hard state together with the contact field
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Nettle
open Moat.Crush Moat.Truncated
variable {L N M : ℕ} [NeZero L] {u : Repulsion} {ψ φ : Wave (Site L)}
    {a b μ : ℝ} {j : Occ (Site L)} {x : Site L}
local notation "𝑲" => Site L
local notation "𝑿" => Wave (Site L)
local notation "𝑽" => volume L
theorem select (h : State u N ψ) (hb : 0 ≤ b) (hμ : 0 ≤ μ) (ht : b+μ ≤ u.strength/2) :
    ∃ M ≤ N, ∃ φ : 𝑿, ∃ S : Finset 𝑲, ∃ D : 𝑲 → 𝑿, State .hard M φ ∧
      S.card ≤ N-M ∧ Localized S D ∧
      expense b φ D + μ*((N:ℝ)-M) ≤ form u ψ := by
  have he : ∑ j ∈ tags ψ, ‖part j ψ‖^2 = 1 := by rw [split_norm,h.unit,one_pow]
  have hs : (tags ψ).Nonempty := by
    by_contra! hn
    simp [hn] at he
  obtain ⟨j,hj,hc⟩ := exists_le_of_sum_le hs
    ((budget hb hμ ht ψ).trans_eq (show form u ψ =
      ∑ j ∈ tags ψ, ‖part j ψ‖^2 * form u ψ by rw [←sum_mul,he,one_mul]))
  have hp := part_pos hj
  have hf := count h.fixed hj
  refine ⟨N-number j,Nat.sub_le _ _,unitVec (part j ψ),cutset j,
    (fun x => (‖part j ψ‖:ℂ)⁻¹ • removed j ψ x),
    ⟨fun m hm => part_fixed j h.fixed m (Finsupp.support_smul hm),
      (part_hard _ _).smul _,unitVec_norm hp⟩,by rw [Nat.sub_sub_self hf];exact count_sites _,
    positions j ψ _,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ‖part j ψ‖^2)
  rw [mul_add,Nettle.normalize hp,Nat.cast_sub hf]
  linarith only [hc]

theorem tight (h : State u N ψ) (ha : 0 < a) (hb : a⁻¹ ≤ b) (hμ : 0 < μ)
    (ht : b+μ ≤ u.strength/2) {n t x : ℝ} (hn : n ≤ density L N)
    (hm : t ≤ μ*(n-x)) (he : form u ψ ≤ t*𝑽) :
    ∃ M ≤ N, ∃ φ : 𝑿, ∃ S : Finset 𝑲, ∃ D : 𝑲 → 𝑿, State .hard M φ ∧
      S.card ≤ N-M ∧ Localized S D ∧ x ≤ density L M ∧ density L M ≤ density L N ∧
      cost a φ ≤ expense b φ D ∧ expense b φ D ≤ form u ψ ∧ μ*S.card ≤ t*𝑽 := by
  obtain ⟨M,hM,φ,S,D,hφ,hS,hD,hf⟩ := select h ((inv_pos.mpr ha).le.trans hb) hμ.le ht
  have hl : (M:ℝ) ≤ N := by exact_mod_cast hM
  have hv := volume_pos L
  have hc := coarse ha hb φ D
  have hf₀ := (positive ha.le φ).trans hc
  refine ⟨M,hM,φ,S,D,hφ,hS,hD,?_,div_le_div_of_nonneg_right hl hv.le,hc,
    (le_add_of_nonneg_right (mul_nonneg hμ.le (sub_nonneg.mpr hl))).trans hf,?_⟩
  · rw [density,le_div_iff₀ hv] at hn ⊢
    apply le_of_mul_le_mul_left _ hμ
    linarith only [mul_le_mul_of_nonneg_left hn hμ.le,mul_le_mul_of_nonneg_right hm hv.le,
      hf.trans he,hf₀]
  · have hs : (S.card:ℝ) ≤ (N:ℝ)-M := by rw [←Nat.cast_sub hM];exact_mod_cast hS
    linarith only [mul_le_mul_of_nonneg_left hs hμ.le,hf.trans he,hf₀]

end Nettle
end Moat
