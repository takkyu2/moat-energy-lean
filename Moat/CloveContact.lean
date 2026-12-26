module

public import Moat.LupinResult
public import Moat.LupinChoose

/-! # A cutoff independent contact bound for the uncorrected source
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Clove
open Moat.Chords Moat.PairLog Moat.Shear Moat.Compass
variable {L : ℕ} [NeZero L] {k l v q P : Site L}
    {r w a σ t τ e δ α B D A b ρ : ℝ}
    {E I H : Type} [Fintype I] [Fintype H] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V : Site L → Site L → E} {m J g : Site L → Site L → ℝ}
    {W : Site L → I × H → ℝ} {Q : I → H → Site L → ℝ} {T : Skein.Input L I E}
local notation "𝑉" => volume L
local notation "𝜂" => (e*α/10^9)
local notation "𝑼" => Flux.source (Flux.collapse W Q) T
local notation "𝑱" => jacobian α 𝜂 σ

open Moat.Lime

theorem contact_le (he : 0 ≤ e) (hA : 0 ≤ A)
    (s : Compass.Grid L α 𝜂 t ρ σ)
    (hW : Sheets α 𝜂 t A W) (hQ : Reads α 𝜂 t b W Q)
    (hb : ∀ j, Flux.tally (fun _ => 1) Q j ≤ B) :
    PairLog.contact 1 𝑼 ≤ π*pool ((1+e)*A) B T := by
  have hh := Lime.sheets he hA s hW hQ
  have h₀ : ∀ P v j i, W P (j,i) ≠ 0 → Q j i v ≠ 0 →
      0 < (1:ℝ) ∧ ∑ i, W P i^2 ≤ ((1+e)*A)*π*1 := by
    intro P v j i hw hq
    exact ⟨one_pos,(hh P v j i hw hq).2.trans
      (mul_le_mul_of_nonneg_left (jacobian_le ..) (by positivity))⟩
  have he₁ := reserve (J:=fun _ _ => 1) (T:=T) (f:=fun _ => 1)
    (by positivity) h₀ (fun _ => zero_le_one) hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he₁ pi_pos.le)
  unfold PairLog.contact bill
  rw [mul_left_comm π]
  simp only [mul_sum,←mul_assoc, mul_one, mul_one_div,div_self pi_ne_zero]
  exact le_rfl

end Clove
end Moat
