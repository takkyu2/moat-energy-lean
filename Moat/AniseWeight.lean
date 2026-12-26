module

public import Moat.AniseCross

/-! # A signed charge with a separate diagonal for the endpoint
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Anise
open Moat.Shear Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k l v q P ζ : Site L}
    {r w a σ t τ e δ α β R C D : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V W : Site L → Site L → E} {F G : Site L → Site L → Site L → E}
    {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)
local notation "𝕆" => Flux.outgoing m

omit [InnerProductSpace ℂ E] in
theorem contacts (a : ℝ) (hd : ∀ P v, W P v ≠ 0 → U P v = 0) :
    contact a (U+W) = contact a U + contact a W := by
  unfold contact
  rw [←mul_add,←sum_add_distrib]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun P _ => ?_
  by_cases h : W P v = 0
  · simp [h]
  simp [hd _ _ h]

theorem price (hσ : 0 < σ) (ha : 0 ≤ a)
    (hb : ∀ k l, |m k l| ≤ 1)
    (hk : ∀ k l v, 𝕆 U k l v ≠ 0 → σ^2 ≤ sumSq k l v)
    (hd : ∀ P v, W P v ≠ 0 → U P v = 0)
    (hm : ∀ k l v, W (k+l) v ≠ 0 → U (l+v) k ≠ 0 →
      m k l = -1 ∧ m l k = -1 ∧ m l v = -1 ∧ m v l = -1) :
    PairLog.weighted a σ (𝕆 (U+W)) ≤ PairLog.weighted 0 σ (𝕆 U) +
      contact (3*a) U + Lime.diagonal σ W + 4*signed σ W U +
      2*Lime.exchange σ W W + contact (3*a) W := by
  have he := (PairLog.excess hσ ha (Flux.contract hb (U+W))).trans
    (add_le_add (coefficient_cost hσ (𝕆 (U+W))) le_rfl)
  rw [split σ hd hm,contacts _ hd,←exact_cost hσ hk] at he
  linarith only [he,Lime.major σ (Flux.contract hb W)]

end Anise
end Moat
