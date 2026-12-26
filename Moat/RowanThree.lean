module

public import Moat.RowanProject

/-! # The tested two- and three-leg functionals survive the projection
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Rowan
open Moat.Mirror Moat.Spectral Moat.Skein Moat.Aegis
open Moat.Chords
open Moat.Ginkgo (send both transport cubic coeff weightedSum square)
variable {L : ℕ} [NeZero L] {I : Type} [Fintype I] [Nonempty I]
    {S : Finset (Site L)} {r a σ : ℝ} {ψ : Wave (Site L)}
    {Y P : Site L → Site L → Site L → Wave (Space I (Site L))}
    {F : Site L → Site L → Wave (Space I (Site L))}
    {T : Verbena.Four L (Wave (Space I (Site L)))}
local notation "𝑲" => Site L
local notation "𝑿" => Wave (Space I (Site L))
local notation "𝑯" => main I r S
local notation "𝑽" => volume L
set_option maxHeartbeats 1000000


theorem null (hf : ∀ k p, F k p ≠ 0 → k ∉ S)
    (h : Skein.Off S Y) (H : 𝑲 → Space I 𝑲 → ℂ) (σ : ℝ)
    {k : 𝑲} (hk : k ∈ S) :
    combined H F (PairLog.coefficient σ Y) k = 0 := by
  have h₁ (p) : F k p = 0 := by_contra fun hh => hf k p hh hk
  have h₂ (p q) : PairLog.coefficient σ Y k p q = 0 :=
    by_contra fun hh => (off_coeff h σ k p q hh).1 hk
  simp only [combined,sumPut,h₁,h₂,map_zero,sum_const_zero,add_zero]

theorem original (hr : 1 < r) (hσ : 0 < σ)
    (hf : ∀ k p, F k p ≠ 0 → k ∉ S ∧ p ∉ S) (h : Skein.Off S Y)
    (hs : ∀ k p q, Y k p q ≠ 0 → σ^2 ≤ PairLog.sumSq k p q) (ψ : Wave 𝑲) :
    (∑ k, (⟪combined 𝑯 F (PairLog.coefficient σ Y) k,
      (g (momentum k):ℂ) • selected I r S ψ k⟫_ℂ).re) =
      Skein.direct r F ψ + Skein.three r Y ψ := by
  rw [← Skein.realize hr hσ (fun k p hh => (hf k p hh).2) h hs]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ S
  · rw [null (fun _ _ hh => (hf _ _ hh).1) h _ _ hk,inner_zero_left,inner_zero_left]
  simp only [selected,Aegis.high,ite_eq_right hk,Complex.ofReal_one,one_smul]

theorem dual (hr : 1 < r) (ha : 0 ≤ a) (S : Finset 𝑲) (D : 𝑲 → 𝑿)
    (ψ : Wave 𝑲) :
    |∑ k, (⟪D k,(g (momentum k):ℂ) • selected I r S ψ k⟫_ℂ).re| ≤
      √(PairLog.expense a D)*√(Truncated.cost a ψ) := by
  refine (PairLog.dual_bound ha D (selected I r S ψ)).trans ?_
  refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sum_le_sum fun k _ => ?_)) (sqrt_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (Truncated.symbol_pos ha _)
  by_cases h : k ∈ S
  · simp [selected,Aegis.high,h]
  simp only [selected,Aegis.high,ite_eq_right h,Complex.ofReal_one,one_smul,preserve I hr,le_refl]

end Rowan
end Moat
