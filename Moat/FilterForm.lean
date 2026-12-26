module

public import Moat.CrossKernel

/-! # A positive Fourier weight on the first annihilation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Localized
open Moat.Dual Moat.Spectral

variable {L : ℕ} [NeZero L] {I J X A : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype A]


def outer (k x y : Site L) := plane k x * conj (plane k y)

omit [Fintype X] in
theorem outer_form (v : Site L → Wave X) (k : Site L) :
    ∑ x, ∑ y, (outer k x y * ⟪v x,v y⟫_ℂ).re = ‖fourier v k‖^2 := by
  rw [←inner_norm_sq,fourier,sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,starRingEnd_self_apply,Complex.re_sum,
    outer,mul_assoc,mul_left_comm (plane k _)]

omit [Fintype X] in
theorem energy_packet (p : Site L → ℝ) (v : Site L → Wave X) :
    energyForm (packet p) v = ∑ k, p k * ‖fourier v k‖^2 := by
  simp only [energyForm,packet,sum_mul,Complex.re_sum,mul_assoc,Complex.re_ofReal_mul]
  simp_rw [←outer_form,outer,mul_assoc,mul_sum]
  conv => lhs; arg 2;ext x;rw [sum_comm]
  rw [sum_comm]

omit [Fintype X] in
theorem fourier_CS (b v : Site L → Wave X) {p : Site L → ℝ} (hp : ∀ k, 0 ≤ p k)
    (h : ∀ k, fourier v k ≠ 0 → 1 ≤ p k) :
    (∑ x, (⟪b x,v x⟫_ℂ).re)^2 ≤ energyForm (packet p) b * ∑ x, ‖v x‖^2 := by
  have he : ∑ k, ⟪fourier b k,fourier v k⟫_ℂ = ∑ x, ⟪b x,v x⟫_ℂ := by
    calc
      _ = ∑ k, ∑ x, ⟪b x, plane k x • fourier v k⟫_ℂ := by
        apply sum_congr rfl
        intro k _
        conv => lhs; lhs; rw [fourier]
        simp only [sum_inner, inner_smul_left, starRingEnd_self_apply, inner_smul_right]
      _ = _ := by rw [sum_comm]; simp_rw [← inner_sum, synthesis]
  let a (k : Site L) := if fourier v k = 0 then 0 else fourier b k
  have ha : ∀ k, ⟪a k,fourier v k⟫_ℂ = ⟪fourier b k,fourier v k⟫_ℂ := by
    intro k
    by_cases hk : fourier v k = 0 <;> simp [a,hk]
  have hb := re_sum_bound a (fourier v)
  simp_rw [ha,←Complex.re_sum,he,Complex.re_sum,parseval] at hb
  rw [energy_packet]
  refine hb.trans (mul_le_mul_of_nonneg_right (sum_le_sum fun k _ => ?_)
    (sum_nonneg fun _ _ => sq_nonneg _))
  unfold a
  split
  · rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (hp _) (sq_nonneg _)
  exact le_mul_of_one_le_left (sq_nonneg _) (h k (by assumption))

theorem first_lift (ψ : Wave (Site L)) (f : Site L → ℝ) (k : Site L) :
    fourier (fun x => dyed (lower (packet f x) ψ)) k =
      (f k:ℂ) • dyed (mode k ψ) := by
  simp only [fourier,packet_apply,dyed,map_sum,map_smul,smul_sum,smul_smul]
  rw [sum_comm]
  simp_rw [show ∀ i x, conj (plane k x) * ((f i : ℂ) * plane i x) =
    (f i:ℂ) * (plane i x * conj (plane k x)) by intros; ring,←sum_smul,
    ←mul_sum,plane_orth']
  simp

theorem first_CS (ψ : Wave (Site L)) {f p : Site L → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hf : ∀ k, f k ≠ 0 → 1 ≤ p k)
    (w : Site L → Wave (Bool × Site L)) :
    (∑ x, (⟪w x,dyed (lower (packet f x) ψ)⟫_ℂ).re)^2 ≤
      energyForm (packet p) w * Spectral.mass ψ f := by
  have h (k : Site L) (hk : fourier (fun x => dyed (lower (packet f x) ψ)) k ≠ 0) :
      1 ≤ p k := by
    apply hf
    intro he
    rw [first_lift,he,Complex.ofReal_zero,zero_smul] at hk
    contradiction
  simpa only [dyed,Color.split_norm (Color.flat_valid Bool (Site L)),packet_mass] using
    fourier_CS w _ hp h

end Localized
end Moat
