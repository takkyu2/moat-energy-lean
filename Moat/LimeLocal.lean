module

public import Moat.LimeCompare

/-! # Localize the signed error without charging its absolute value outside the comparison region
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lime
open Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k l v q P : Site L}
    {r w a σ t τ e δ α B D : ℝ}
    {E : Type*} [NormedAddCommGroup E]
    {U V : Site L → Site L → E} {F : Site L → Site L → Site L → E}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)

variable {Ω : Site L → Prop} {g h m : Site L → Site L → ℝ}

def mask (Ω : Site L → Prop) (_ v : Site L) : ℝ := if Ω v then 1 else 0
def tail (Ω : Site L → Prop) (g : Site L → Site L → ℝ) (P v : Site L) :=
  if Ω v then 0 else g P v

theorem localize (hD : 0 ≤ D) (hd : 0 < δ)
    (hs : ∀ P v, V P v ≠ 0 → Ω v)
    (hu : ∀ P v, U P v ≠ 0 → h P v ≤ g P v ∧ (Ω v → g P v ≤ D))
    (hv : ∀ P v, V P v ≠ 0 → |h P v| ≤ D) :
    bill h U ≤ bill h V+bill (tail Ω g) U +
      δ*D*bill (mask Ω) V + (1+1/δ)*D*bill (mask Ω) (U-V) := by
  have hl := volume_pos L
  unfold bill
  rw [mul_left_comm (δ*D),mul_left_comm ((1+1/δ)*D),←mul_add,←mul_add,←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun v _ => sum_le_sum fun P _ => ?_
  by_cases ho : Ω v
  · simp only [mask,tail,ite_eq_left ho,one_mul,zero_mul,add_zero,Pi.sub_apply]
    rw [mul_assoc δ,mul_assoc (1+1/δ)]
    exact signed hd _ _ (fun h₀ =>
      ⟨hD,(hu P v h₀).1.trans ((hu P v h₀).2 ho)⟩) (hv P v)
  have h₀ : V P v = 0 := by_contra fun hn => ho (hs P v hn)
  simp only [mask,tail,ite_eq_right ho,h₀,norm_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_mul,zero_add,add_zero]
  by_cases hh : U P v = 0
  · simp [hh]
  exact mul_le_mul_of_nonneg_right (hu P v hh).1 (sq_nonneg _)

theorem residual
    (hs : ∀ P v, V P v ≠ 0 → Ω v)
    (hu : ∀ P v, U P v ≠ 0 → h P v ≤ g P v ∧ (Ω v → g P v ≤ D))
    (hv : ∀ P v, V P v ≠ 0 → h P v ≤ D) :
    bill h (U-V) ≤ bill (tail Ω g) U + D*bill (mask Ω) (U-V) := by
  have hl := volume_pos L
  unfold bill
  rw [mul_left_comm D,←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun v _ => sum_le_sum fun P _ => ?_
  by_cases ho : Ω v
  · simp only [mask,tail,ite_eq_left ho,one_mul,zero_mul,zero_add]
    by_cases h₀ : V P v = 0
    · by_cases h₁ : U P v = 0
      · simp [h₀,h₁]
      exact mul_le_mul_of_nonneg_right ((hu P v h₁).1.trans ((hu P v h₁).2 ho)) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (hv P v h₀) (sq_nonneg _)
  have h₀ : V P v = 0 := by_contra fun hn => ho (hs P v hn)
  simp only [mask,tail,ite_eq_right ho,Pi.sub_apply,h₀,sub_zero,mul_zero,zero_mul,add_zero]
  by_cases hh : U P v = 0
  · simp [hh]
  exact mul_le_mul_of_nonneg_right (hu P v hh).1 (sq_nonneg _)

theorem bill_sub (hh : ∀ P v, 0 ≤ h P v) (U V : Site L → Site L → E) :
    bill h V ≤ 2*bill h U+2*bill h (U-V) := by
  have hl := volume_pos L
  unfold bill
  rw [mul_left_comm 2,mul_left_comm 2 (2/𝑉),←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun v _ => sum_le_sum fun P _ => ?_
  rw [mul_left_comm 2,mul_left_comm 2 (h P v),←mul_add,Pi.sub_apply,Pi.sub_apply]
  refine mul_le_mul_of_nonneg_left ?_ (hh P v)
  have ht : ‖V P v‖ ≤ ‖U P v‖+‖U P v-V P v‖ := by
    linarith only [(abs_le.mp (abs_norm_sub_norm_le (U P v) (V P v))).1]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2,sq_nonneg (‖U P v‖-‖U P v-V P v‖)]

end Lime
end Moat
