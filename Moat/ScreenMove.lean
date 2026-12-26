module

public import Moat.ScreenTotal

/-! # Moving an arbitrary subfamily of the remote modes through the local record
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


theorem exchange (ψ : Wave (Site L)) (T : Tag L) (f g m : Site L → ℝ) :
    P ψ (put f T) g m = P ψ (put m T) f g := by
  simp only [P_eq,put,LinearMap.comp_apply,raise_adj]
  refine sum_congr rfl fun x _ => ?_
  rw [lower_comm (channel f x) (channel m x),lower_comm (channel f x) (channel g x)]

theorem sublist (B : I → (Bool × Site L) → ℂ) (e : J ↪ I) :
    Guard.Included (B ∘ e) B := by
  intro ψ
  have h := sum_le_sum_of_subset_of_nonneg (f := fun i => ‖lower (B i) ψ‖^2)
    (subset_univ (univ.image e)) (fun _ _ _ => sq_nonneg _)
  rw [sum_image e.injective.injOn] at h
  exact h

def takeCost (Q : I → Site L → ℝ) (a b : ℝ) :=
  √(1/b^2 + 2*(∑ i, area (Q i))/volume L/a)

theorem takeCost_pos (Q : I → Site L → ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < takeCost Q a b := by
  have := volume_pos L
  unfold takeCost area
  positivity

theorem last_trace (Q : I → Site L → ℝ) (x : Site L) :
    Guard.trace (remote Q x) ≤ 2*(∑ i, area (Q i))/volume L := by
  rw [mul_sum,sum_div]
  exact sum_le_sum fun i _ => channel_weight (Q i) x

def bundle (c : ℝ) (Q : I → Site L → ℝ) (T : Tag L) : Family L Unit I :=
  fun x _ i => divided c (put (Q i) T) x

theorem moves (hb : 0 < b) (ha : 0 < a) (hf : ∀ x, weight (channel f x) ≤ a)
    (Z : Finset (Site L)) (r : ℝ) (g : Site L → ℝ) (Q : I → Site L → ℝ) (e : J ↪ I)
    (hc : 0 < c) (h : takeCost (Q ∘ e) a b ≤ c) :
    Free (bundle c (Q ∘ e) (V Z r b f g Q ha)) := by
  constructor
  · intro x φ
    simp only [Fintype.sum_unique,one_mul,bundle,divided,LinearMap.smul_apply,norm_smul,norm_inv,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,mul_pow,inv_pow,←mul_sum]
    rw [inv_mul_le_iff₀ (by positivity)]
    have he := (sublist (fun i => Guard.scale b (remote Q x i)) e).trans (last Z r b f g Q x)
    have hh := Guard.moves (B:=remote (Q ∘ e) x) (b:=b) ha (hf x) he φ
    have hv := volume_pos L
    have hm : 1/b^2 + 2*(∑ i, area ((Q ∘ e) i))/volume L/a ≤ c^2 :=
      (Real.sqrt_le_iff.mp h).2
    have hk : 1 + b^2 * Guard.trace (remote (Q ∘ e) x)/a ≤ b^2 * c^2 := by
      have hz := mul_le_mul_of_nonneg_left ((add_le_add_right
        (div_le_div_of_nonneg_right (last_trace (Q ∘ e) x) ha.le) _).trans hm) (sq_nonneg b)
      rwa [mul_add,mul_one_div,mul_div_assoc' _ _ a,div_self (by positivity : b^2 ≠ 0)] at hz
    rw [←mul_le_mul_iff_right₀ (by positivity : 0 < b^2),←mul_assoc _ (c^2)]
    exact hh.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
  intro x _ i z φ
  simp only [bundle,divided,LinearMap.smul_apply,map_smul]
  exact congrArg ((c:ℂ)⁻¹ • ·) ((core_clean Z r b f g Q ha).put_free ((Q ∘ e) i) x z φ)

theorem transfer (hz : Admissible r Z) (ψ : Wave (Site L)) (T : Tag L)
    (f g m : Site L → ℝ) (D Q : I → Site L → ℝ)
    (h : ∀ k l, χ Z r (k+l)*g k*m l = ∑ i, D i k*Q i l) :
    P ψ (smooth Z r (put f T)) g m = ∑ i, P ψ (put (Q i) T) f (D i) := by
  simp_rw [←exchange ψ T f]
  simp only [P,bill,rank,atom_smooth hz]
  rw [show (∑ i, ∑ k, ∑ l, D i k*Q i l*Spectral.atom ψ (put f T) k l) =
    ∑ k, ∑ l, ∑ i, D i k*Q i l*Spectral.atom ψ (put f T) k l from by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [←sum_mul,←h];ring

end Screen
end Moat
