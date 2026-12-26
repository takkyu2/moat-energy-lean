module

public import Moat.CactusTrace
public import Moat.FluxSource

/-! # Exchange of the center with either creation leg
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cactus
open Moat.Chords Moat.Skein
variable {L : ℕ} [NeZero L] {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x k p q P v : Site L} {r s t σ ε a B : ℝ}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
set_option maxHeartbeats 750000


variable {m : Site L → Site L → ℝ} {U : Site L → Site L → E}
local notation "𝑮" => Flux.outgoing m U
local notation "𝑪" => shiftV (PairLog.coefficient σ 𝑮)
omit [NeZero L] in
theorem swap (hs : ∀ k p, m k p = m p k) (U : 𝑲 → 𝑲 → E) (k p v : 𝑲) :
    PairLog.triple (Flux.outgoing m U) k p v = PairLog.triple (Flux.outgoing m U) p k v := by
  unfold PairLog.triple Flux.outgoing
  rw [hs k p,hs p v,hs v k,add_comm k p,add_comm p v,add_comm v k]
  abel

omit [NeZero L] in
theorem even (hs : ∀ k p, m k p = m p k) (k p v : 𝑲) :
    𝑪 k p v = 𝑪 k v p := by
  have hp : PairLog.propagator σ k p v = PairLog.propagator σ k v p := by
    unfold PairLog.propagator PairLog.sumSq
    rw [add_right_comm]
  unfold shiftV PairLog.coefficient
  rw [hp,swap hs U k p v,PairLog.triple_rotate 𝑮 v p k,PairLog.triple_rotate 𝑮 k v p]

theorem together (hσ : 0 < σ) (hs : ∀ k p, m k p = m p k) (k p v : 𝑲) :
    ‖𝑪 k p v + 𝑪 p k v‖ ≤ 𝑽⁻¹ * ‖PairLog.triple 𝑮 k p v‖ := by
  have hv := volume_pos L
  have hp : PairLog.propagator σ p k v = PairLog.propagator σ k p v := by
    unfold PairLog.propagator PairLog.sumSq
    rw [add_comm (height p^2)]
  have he : 𝑪 k p v + 𝑪 p k v =
      (((𝑽⁻¹*((height k^2+height p^2)*PairLog.propagator σ k p v):ℝ)):ℂ) •
        PairLog.triple 𝑮 k p v := by
    unfold shiftV PairLog.coefficient
    rw [hp,swap hs U p k v,←mul_smul,←mul_smul,←add_smul]
    congr 1
    simp only [height,sq_abs]
    push_cast
    ring
  have h := (sq_pos_of_pos hσ).trans_le (le_max_left _ (PairLog.sumSq k p v))
  have hh : height k^2+height p^2 ≤ max (σ^2) (PairLog.sumSq k p v) :=
    (le_add_of_nonneg_right (sq_nonneg (height v))).trans (le_max_right ..)
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,PairLog.propagator,
    abs_of_nonneg (by positivity)]
  gcongr
  exact mul_le_of_le_one_right (by positivity) ((mul_inv_le_iff₀ h).mpr (by simpa using hh))

end Cactus
end Moat
