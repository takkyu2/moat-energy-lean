module

public import Moat.LadderReduction

/-! # Bounded multiplicity of enlarged transverse zones in the weighted occupation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Wheel
open Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan

variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C : ℝ}
    {f g : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}

open Moat.Screen Moat.Bridge
variable {m : ℕ} {H : ℝ} {I : Type} [Fintype I] {Q : I → Site L → ℝ}

open Moat.Ladder


theorem separate (hd : 0 < d) {i n : ℕ} (hin : i+4 ≤ n) :
    64*width d i < width d n := by
  have he : (4:ℝ)^(i+4) ≤ 4^n := pow_le_pow_right₀ (by norm_num) hin
  rw [pow_add] at he
  unfold width
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 8*d),
    show 0 < (4:ℝ)^i*d by positivity]

theorem overlap (hd : 0 < d) (m : ℕ) (l : Site L) :
    #{i : Fin m | l ∈ Prism.zone L (width d i)} ≤ 4 := by
  have h {i n : Fin m} (hi : l ∈ Prism.zone L (width d i))
      (hn : l ∈ Prism.zone L (width d n)) : ¬ i.val+4 ≤ n.val := by
    intro hin
    linarith only [separate hd hin,(mem_filter.mp hi).2.2,(mem_filter.mp hn).2.1]
  rw [←card_range 4]
  refine card_le_card_of_injOn (fun i : Fin m => i.val%4)
    (fun i _ => mem_range.mpr (Nat.mod_lt _ (by decide))) ?_
  intro i hi n hn he
  have h₁ := (mem_filter.mp hi).2
  have h₂ := (mem_filter.mp hn).2
  have hi' := h h₁ h₂
  have hn' := h h₂ h₁
  change i.val%4 = n.val%4 at he
  exact Fin.ext (by omega)

theorem fund_sum (ψ : Wave (Site L)) (H : ℝ) (hd : 0 < d) (m : ℕ) :
    ∑ i : Fin m, fund ψ H (Prism.zone L (width d i)) ≤ 4*fund ψ H univ := by
  let F (k : Site L) := Track.tax H k*‖mode k ψ‖^2
  have he (i : Fin m) :
      fund ψ H (Prism.zone L (width d i)) =
      ∑ k, if k ∈ Prism.zone L (width d i) then F k else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    rfl
  simp_rw [he]
  rw [sum_comm,fund,Lens.amount,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast overlap hd m k)
    (mul_nonneg (Track.tax_nonneg ..) (sq_nonneg _))

theorem count_sum {rep : Repulsion} (hψ : State rep N ψ) (hh : 0 < H) (hd : 0 < d)
    (he : kinetic ψ ≤ H^2*N) (m : ℕ) :
    ∑ i : Fin m, (Ladder.count ψ H (width d i))^2 ≤ 64*N := by
  simp only [Ladder.count,sq_sqrt (fund_pos ..)]
  exact (fund_sum ψ H hd m).trans ((mul_le_mul_of_nonneg_left
    (fund_upper hψ hh he _) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

end Wheel
end Moat
