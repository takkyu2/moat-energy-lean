module

public import Moat.CloveContact
public import Moat.LoamResult

/-! # Plain mass of the unresolved part of the transverse source
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mint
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


omit [NeZero L] in
theorem large (hw : 0 < w) (hσ : 0 < σ) (hα : 0 < α) (hα' : α ≤ 1) (v : Site L) :
    1 ≤ Lime.charge α σ w v := by
  obtain ⟨ht,ht'⟩ := transverseMin_pos hα hα' v
  have h₁ := log_nonneg ((one_le_div ht).mpr ht')
  have h₂ := log_nonneg ((one_le_div (PairLog.radius_pos hσ v)).mpr (le_max_right w _))
  have h₃ : 1 ≤ tax w v := one_le_pow₀ ((one_le_div hw).mpr
    (le_add_of_nonneg_right (height_nonneg _)))
  unfold Lime.charge
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith [pi_gt_three]) (by norm_num))
    (one_le_mul_of_one_le_of_one_le h₃ (by unfold PairLog.loss; linarith only [h₁,h₂]))

theorem tail {Ω : Site L → Prop} {f : Site L → ℝ}
    (he : 0 ≤ e) (hA : 0 ≤ A)
    (s : Compass.Grid L α 𝜂 t ρ σ)
    (hW : Sheets α 𝜂 t A W) (hQ : Reads α 𝜂 t b W Q)
    (hf : ∀ v, 1 ≤ f v) (hb : ∀ j, Flux.tally (Lime.outside Ω f) Q j ≤ B)
    (hs : ∀ P v, V P v ≠ 0 → Ω v) :
    PairLog.contact 1 (𝑼-V) ≤ Lime.bill (Lime.mask Ω) (𝑼-V) +
      π*pool ((1+e)*A) B T := by
  have hh := Lime.sheets he hA s hW hQ
  have h₀ : ∀ P v j i, W P (j,i) ≠ 0 → Q j i v ≠ 0 →
      0 < (1:ℝ) ∧ ∑ i, W P i^2 ≤ ((1+e)*A)*π*1 := by
    intro P v j i hw hq
    exact ⟨one_pos,(hh P v j i hw hq).2.trans
      (mul_le_mul_of_nonneg_left (jacobian_le ..) (by positivity))⟩
  have h₁ : ∀ v, 0 ≤ Lime.outside Ω f v := by
    intro v
    unfold Lime.outside
    split
    · exact le_rfl
    exact zero_le_one.trans (hf v)
  have he₁ := reserve (J:=fun _ _ => 1) (T:=T)
    (by positivity) h₀ h₁ hb
  have ht : π*bill (fun _ v => Lime.outside Ω f v/(π*1)) 𝑼 =
      bill (fun _ v => Lime.outside Ω f v) 𝑼 := by
    unfold bill
    rw [mul_left_comm π]
    simp only [mul_sum,←mul_assoc,mul_one,mul_div_cancel₀ _ pi_ne_zero]
  have hn := mul_le_mul_of_nonneg_left he₁ pi_pos.le
  rw [ht] at hn
  refine le_trans ?_ (add_le_add le_rfl hn)
  unfold PairLog.contact bill
  rw [←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by have := volume_pos L; positivity)
  simp only [←sum_add_distrib]
  refine sum_le_sum fun v _ => sum_le_sum fun P _ => ?_
  by_cases h : Ω v
  · simp [Lime.mask,Lime.outside,h]
  have hz : V P v = 0 := Classical.byContradiction fun hn => h (hs _ _ hn)
  simpa [Lime.mask,Lime.outside,h,hz] using mul_le_mul_of_nonneg_right (hf v)
    (sq_nonneg ‖𝑼 P v‖)

end Mint
end Moat
