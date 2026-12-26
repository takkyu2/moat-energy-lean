module

public import Moat.ScreenMass
public import Moat.ScreenFree

/-! # A bound for the filtered high radial insertion against two low modes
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


theorem P_plus (ψ : Wave (Site L)) (T U : Tag L) (f g : Site L → ℝ) :
    P ψ (T+U) f g = P ψ T f g + P ψ U f g := by
  simp only [P_eq,Pi.add_apply,LinearMap.add_apply,inner_add_left,
    Complex.add_re,sum_add_distrib]

theorem spread (ψ : Wave (Site L)) (Z : Finset (Site L)) (r : ℝ) (T : Tag L)
    (f g : Site L → ℝ) :
    P ψ (smooth Z r T) f g =
    ∑ y, ∑ x, K Z (thick L r) y x *
      (⟪T y (dyed ψ),lower (channel g x) (lower (channel f x) (dyed ψ))⟫_ℂ).re := by
  rw [P_eq]
  simp only [smooth_apply,sum_inner,Complex.re_sum,inner_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [K_swap]

theorem leakage_square (hz : Admissible r Z) (hb : b^2*4000000 ≤ 1) (ha : 0 < a)
    (hf : ∀ x, weight (channel f x) ≤ a) (ψ : Wave (Site L)) (g : Site L → ℝ)
    (Q : I → Site L → ℝ) :
    (b^2*P ψ (smooth Z r (put g (V Z r b f g Q ha))) f f)^2 ≤
      6*Spectral.mass ψ f * Spectral.mass ψ g := by
  rw [spread,mul_sum,←channel_mass,←channel_mass]
  conv => rhs;lhs;rw [mul_sum]
  refine cross_sum _ _ _ (fun _ => by positivity) (fun _ => sq_nonneg _) ?_
  intro y
  exact Guard.leakage ha (low Z r b f g Q y) (low_trace hz hb ha hf y)
    (channel f y) (channel g y) (dyed ψ)

def Test (Z : Finset (Site L)) (r b : ℝ) (f g : Site L → ℝ)
    (Q : I → Site L → ℝ) (ha : 0 < a) :=
  smooth Z r (put f (V Z r b f g Q ha)) + smooth Z r (put g (V Z r b f g Q ha))

def testNorm (r t a b : ℝ) :=
  4000000 + √(192*r*t*4000000/a + 4000000^3/b^2)

theorem testNorm_pos (r t a b : ℝ) : 0 < testNorm r t a b := by
  unfold testNorm
  positivity

theorem limit (hz : Admissible r Z)
    (ht : 0 < t) (htr : t ≤ r) (ht' : t ≤ 1/100) (hl : 1 ≤ t*L)
    (hg : Across.UnitMask g) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hb : 0 < b) (ha : 0 < a) (hf : ∀ y, weight (channel f y) ≤ a)
    (Q : I → Site L → ℝ) :
    Limited (Test Z r b f g Q ha) (testNorm r t a b) :=
  (smooth_limit hz (clean_low Z r b g Q ha hf)).plus (high_limit hz ht htr ht' hl hg he hb ha hf Q)

def untouched (ψ : Wave (Site L)) (T : Tag L) (Z : Finset (Site L))
    (r : ℝ) (f : Site L → ℝ) := P ψ T f f - P ψ (smooth Z r T) f f

theorem signal (hz : Admissible r Z) (hb : b^2*4000000 ≤ 1) (hb' : 0 < b) (ha : 0 < a)
    (hf : ∀ x, weight (channel f x) ≤ a) (hg : ∀ k, g k * f k = 0)
    (hQ : ∀ i k, Q i k * f k = 0) (hu : ‖ψ‖ = 1) :
    Spectral.mass ψ f ≤ 4*P ψ (Test Z r b f g Q ha) f f +
      44*a*volume L + 16*b^2*massCost ψ f g Q +
      4*|untouched ψ (put f (V Z r b f g Q ha)) Z r f| +
      4*√(6*Spectral.mass ψ f * Spectral.mass ψ g)/b^2 := by
  have he' := neg_le_abs (b^2*P ψ (smooth Z r (put g (V Z r b f g Q ha))) f f)
  have hz₁ : -(4*P ψ (smooth Z r (put g (V Z r b f g Q ha))) f f) ≤
      4*√(6*Spectral.mass ψ f * Spectral.mass ψ g)/b^2 := by
    rw [le_div_iff₀ (by positivity)]
    have hsq := leakage_square hz hb ha hf ψ g Q
    rw [←sq_abs] at hsq
    linarith only [he',le_sqrt_of_sq_le hsq]
  rw [Test,P_plus,untouched]
  linarith only [hz₁,low_capture hz hb ha hf hg hQ hu,le_abs_self
    (P ψ (put f (V Z r b f g Q ha)) f f - P ψ (smooth Z r (put f (V Z r b f g Q ha))) f f)]

end Screen
end Moat
