module

public import Moat.OrbitBill
public import Moat.TruncatedBand

/-! # Splitting the kinetic cost on a fixed band without double counting
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Orbit
open Moat.Trio Moat.Mirror Moat.Spectral
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {U : Site L → J → ℝ} {T : Site L → J → Mirror.Op I (Site L)}
    {Z : Finset (Site L)} {ψ : Wave (Site L)} {ρ B f : Site L → ℝ}
    {r s d a b A M D δ : ℝ}

variable {K : Type} [Fintype K] {m n : K → Site L → ℝ} {c : K → ℝ}

variable {W : K → K → ℝ}

open Chords
variable {R : ℝ}


theorem debit_nonneg (hm : ∀ i k, 0 ≤ m i k) (c : K → ℝ) (ψ : Wave (Site L)) :
    0 ≤ debit m c ψ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hm _ _) (by positivity)

omit [NeZero L] in
theorem fraction (hm : ∀ i k, 0 ≤ m i k) (ht : ∀ k, ∑ i, m i k ≤ 1)
    (hd : ∀ i k, m i k ≠ 0 → δ ≤ height k ∧ c i^2 ≤ height k^2 ∧ height k^2 ≤ b)
    (hl : ∀ k, f k ≠ 0 → height k < δ ∧ |f k| ≤ height k ∧ height k^2 ≤ b)
    (k : Site L) :
    (f k)^2 + ∑ i, m i k * c i^2 ≤ if height k^2 ≤ b then height k^2 else 0 := by
  by_cases hk : f k = 0
  · rw [hk,zero_pow (by decide),zero_add]
    split
    · refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg _) (ht k))
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      by_cases h : m i k = 0
      · simp [h]
      rw [mul_comm (m i k)]
      exact mul_le_mul_of_nonneg_right (hd i k h).2.1 (hm i k)
    · rename_i he
      exact le_of_eq (sum_eq_zero fun i _ => by
        rw [show m i k = 0 from Classical.byContradiction fun h => he (hd i k h).2.2,zero_mul])
  obtain ⟨h1,h2,h3⟩ := hl k hk
  have he (i : K) : m i k = 0 := Classical.byContradiction fun h => h1.not_ge (hd i k h).1
  simp only [he,zero_mul,sum_const_zero,add_zero,ite_eq_left h3]
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h2 2

theorem kinetic_split (hm : ∀ i k, 0 ≤ m i k) (ht : ∀ k, ∑ i, m i k ≤ 1)
    (hd : ∀ i k, m i k ≠ 0 → δ ≤ height k ∧ c i^2 ≤ height k^2 ∧ height k^2 ≤ b)
    (hl : ∀ k, f k ≠ 0 → height k < δ ∧ |f k| ≤ height k ∧ height k^2 ≤ b)
    (ψ : Wave (Site L)) :
    Spectral.mass ψ f + debit m c ψ ≤ Truncated.band b ψ := by
  rw [Spectral.mass,debit,Truncated.band,sum_filter]
  conv => lhs;rhs;rw [sum_comm]
  rw [←sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have he := mul_le_mul_of_nonneg_right (fraction hm ht hd hl k) (sq_nonneg ‖mode k ψ‖)
  simpa only [add_mul,ite_mul,zero_mul,height,sq_abs,sum_mul,mul_assoc] using he

theorem two {x y w F H P Q : ℝ} (hw : 0 ≤ w)
    (hx : w*x^2 ≤ P*F) (hy : w*y^2 ≤ Q*H)
    (hf : 0 ≤ F) (hh : 0 ≤ H) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    w*(|x|+|y|)^2 ≤ (P+Q)*(F+H) := by
  have he : 2*w * |x| * |y| ≤ P*H + Q*F := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,sq_abs,sq_abs]
    nlinarith only [mul_le_mul hx hy (by positivity) (by positivity),sq_nonneg (P*H-Q*F)]
  rw [add_sq,sq_abs,sq_abs]
  linarith only [he,hx,hy]

theorem both {x y w P Q : ℝ} (hw : 0 ≤ w)
    (hm : ∀ i k, 0 ≤ m i k) (ht : ∀ k, ∑ i, m i k ≤ 1)
    (hd : ∀ i k, m i k ≠ 0 → δ ≤ height k ∧ c i^2 ≤ height k^2 ∧ height k^2 ≤ b)
    (hl : ∀ k, f k ≠ 0 → height k < δ ∧ |f k| ≤ height k ∧ height k^2 ≤ b)
    (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hx : w*x^2 ≤ P*Spectral.mass ψ f) (hy : w*y^2 ≤ Q*debit m c ψ) :
    w*(|x|+|y|)^2 ≤ (P+Q)*Truncated.band b ψ :=
  (two hw hx hy (mass_nonneg _ _) (debit_nonneg hm _ _) hp hq).trans
    (mul_le_mul_of_nonneg_left (kinetic_split hm ht hd hl ψ) (add_nonneg hp hq))

end Orbit
end Moat
