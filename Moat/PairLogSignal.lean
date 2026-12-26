module

public import Moat.PairLogCyclic

/-! # The complete cyclic charge including the finite contact term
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

def amount (σ : ℝ) (F : Site L → Site L → Site L → E) :=
  2/(3*𝑉^2) * total (fun k l v => ‖triple F k l v‖^2 * propagator σ k l v)

def contact (a : ℝ) (U : Site L → Site L → E) :=
  (2/𝑉) * ∑ v, ∑ P, a*‖U P v‖^2

theorem charge_three (σ : ℝ) (hw : 0 < w)
    (h : ∀ k l v, ‖F k l v‖ ≤ ‖U (k+l) v‖) :
    amount σ F ≤ (2/𝑉) * ∑ v, ∑ P, row σ w P v*‖U P v‖^2 := by
  have hv := volume_pos L
  have hh := cycles hw σ F
  rw [regroup (fun k l v => ‖F k l v‖^2*meter σ w k l v)] at hh
  have he (P v k : Site L) : ‖F k (P-k) v‖ ≤ ‖U P v‖ := by
    simpa only [add_sub_cancel] using h k (P-k) v
  have h₀ := sum_le_sum (s:=univ) fun v _ => sum_le_sum (s:=univ) fun P _ =>
    column (U:=U) σ w P v (he P v)
  simp only [←mul_sum] at h₀
  rw [amount]
  refine (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left h₀ (by norm_num))) (by positivity)).trans_eq ?_
  field_simp

theorem signal (hσ : 0 < σ) (hσ' : σ ≤ 1) (hw : 0 < w) (hw' : w ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1) (he₀ : e*log (1/w) ≤ 1)
    (hs : step L ≤ e*σ) (hm : 1 ≤ σ*L) (hL : 1 ≤ w*L)
    (hα : 0 < α) (J : Site L → Site L → ℝ)
    (h : ∀ k l v, ‖F k l v‖ ≤ ‖U (k+l) v‖)
    (ht : ∀ P v, U P v ≠ 0 → 10^16*radius σ v ≤ α^2)
    (hp : ∀ P v, U P v ≠ 0 →
      ∃ o k l, Arc α (e*α/10^9) σ o P k l ∧ jac o l = J P v)
    (a : ℝ) :
    amount σ F + contact a U ≤
      (2/𝑉) * ∑ v, ∑ P, (price (J P v) σ w v+a)*‖U P v‖^2 := by
  have hv := volume_pos L
  refine (add_le_add (charge_three σ hw h) (le_refl (contact a U))).trans ?_
  unfold contact
  rw [←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [←sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [←sum_add_distrib]
  refine sum_le_sum fun P _ => ?_
  rw [←add_mul]
  by_cases hz : U P v = 0
  · simp [hz]
  obtain ⟨o,k,l,hq,hj⟩ := hp P v hz
  rw [←hj]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (arc hσ hσ' hw hw' he he' he₀ hs hm hL hα (ht P v hz) hq) le_rfl) (sq_nonneg _)

end PairLog
end Moat
