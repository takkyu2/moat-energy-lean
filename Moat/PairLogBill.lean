module

public import Moat.PairLogModes

/-! # Sharp bound for twice the coefficient norm with both exchange terms
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace PairLog

open Moat.Atlas Moat.Chords Moat.Shear
variable {L : ℕ} [NeZero L] {k l q P : Site L}
  {r t w u a b e δ s₀ T B D A d α η : ℝ}
local notation "𝑉" => volume L


variable {v m n : Site L} {σ b₀ : ℝ}

variable {E : Type*} [NormedAddCommGroup E] {U : Site L → Site L → E}
    {F : Site L → Site L → Site L → E}

variable [InnerProductSpace ℂ E]

theorem contract (hσ : 0 < σ) (hσ' : σ ≤ 1) (hw : 0 < w) (hw' : w ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1) (he₀ : e*log (1/w) ≤ 1)
    (hs : step L ≤ e*σ) (hm : 1 ≤ σ*L) (hL : 1 ≤ w*L)
    (hα : 0 < α) (J : Site L → Site L → ℝ)
    (h : ∀ k l v, ‖F k l v‖ ≤ ‖U (k+l) v‖)
    (ht : ∀ P v, U P v ≠ 0 → 10^16*radius σ v ≤ α^2)
    (hp : ∀ P v, U P v ≠ 0 →
      ∃ o k l, Arc α (e*α/10^9) σ o P k l ∧ jac o l = J P v)
    (a : ℝ) :
    2 * total (fun k l v => ‖coefficient σ F k l v‖^2) + contact a U ≤
      (2/𝑉) * ∑ v, ∑ P, (price (J P v) σ w v+a)*‖U P v‖^2 := by
  exact (add_le_add (coefficient_cost hσ F) le_rfl).trans
    (signal hσ hσ' hw hw' he he' he₀ hs hm hL hα J h ht hp a)

end PairLog
end Moat
