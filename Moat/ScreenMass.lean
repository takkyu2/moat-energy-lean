module

public import Moat.Screen

/-! # The total charge in the denominator and the signal before filtering
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Screen
open Moat.Spectral Moat.Record Moat.Cloud Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J] {Z : Finset (Site L)}
    {a b t r d c : ℝ} {f g m : Site L → ℝ} {Q : I → Site L → ℝ}
    {ψ : Wave (Site L)} {T U : Tag L}


theorem sum_list {W : Site L → Site L → ℝ} {D : ℝ}
    (hW : ∀ y, ∑ x, |W x y| ≤ D) (b : ℝ) (f : Site L → ℝ) (ψ : Wave (Site L)) :
    ∑ x, LocalTest.localMass (Guard.list b (W x) (channel f)) (dyed ψ) ≤
      b^2 * (D * Spectral.mass ψ f) := by
  simp only [Guard.list_mass,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [sum_comm,←channel_mass,mul_sum]
  exact sum_le_sum fun y _ => by
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (hW y) (sq_nonneg _)

theorem sum_remote (b : ℝ) (Q : I → Site L → ℝ) (ψ : Wave (Site L)) :
    ∑ x, LocalTest.localMass (fun i => Guard.scale b (remote Q x i)) (dyed ψ) =
      b^2 * ∑ i, Spectral.mass ψ (Q i) := by
  simp only [LocalTest.localMass,remote,Guard.lower_scale,norm_smul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,←mul_sum]
  rw [sum_comm]
  simp_rw [channel_mass]

def massCost (ψ : Wave (Site L)) (f g : Site L → ℝ) (Q : I → Site L → ℝ) :=
  4000000*Spectral.mass ψ f + Spectral.mass ψ g + ∑ i, Spectral.mass ψ (Q i)

theorem total (hz : Admissible r Z) (b : ℝ) (f g : Site L → ℝ) (Q : I → Site L → ℝ)
    (ψ : Wave (Site L)) :
    ∑ x, LocalTest.localMass (bank Z r b f g Q x) (dyed ψ) ≤ b^2 * massCost ψ f g Q := by
  have hh (y : Site L) : ∑ x, |K Z (thick L r) x y| ≤ 4000000 := by
    simp_rw [K_swap Z _ _ y]
    exact hz.K_bound y
  have he (y : Site L) : ∑ x, |M Z x y| ≤ 1 := by
    simp_rw [abs_of_nonneg (M_nonneg Z _ _),M_swap Z _ y]
    exact (M_sum hz.2.1 y).le
  simp only [bank,Guard.mass_join,sum_add_distrib,sum_remote]
  refine (add_le_add (sum_list hh b f ψ) (add_le_add (sum_list he b g ψ) le_rfl)).trans_eq ?_
  rw [massCost]
  ring

theorem low_capture (hz : Admissible r Z) (hb : b^2*4000000 ≤ 1) (ha : 0 < a)
    (hf : ∀ x, weight (channel f x) ≤ a) (hg : ∀ k, g k * f k = 0)
    (hQ : ∀ i k, Q i k * f k = 0) (hu : ‖ψ‖ = 1) :
    Spectral.mass ψ f ≤ 4*P ψ (put f (V Z r b f g Q ha)) f f +
      44*a*volume L + 16*b^2 * massCost ψ f g Q := by
  have hh := sum_le_sum (s:=univ) fun x _ =>
    Guard.capture (hf x) ha (bank Z r b f g Q x) (dyed ψ)
  have he : ‖dyed ψ‖ = 1 := (Color.split_norm (Color.flat_valid Bool _) ψ).trans hu
  have hp := sum_le_sum (s:=univ) fun x _ => penalty hz hb ha hf hg hQ x
  simp only [he,one_pow,mul_one,sum_add_distrib,←mul_sum,channel_mass,sum_const,
    nsmul_eq_mul,card_univ,card_site,Nat.cast_pow] at hh hp
  rw [P_eq]
  have ht := total hz b f g Q ψ
  simp only [volume,put,V,Guard.readout,LinearMap.comp_apply] at hh ⊢
  linarith only [hh,hp,ht]

end Screen
end Moat
