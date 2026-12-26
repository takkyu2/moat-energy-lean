module

public import Moat.GraftCap

/-! # A size-independent multiplication bound up to degree eight
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Graft
open Moat.Bath
variable {X Y : Type} [Fintype X] [Fintype Y] {d e j L : ℕ} [NeZero L]
    {u v w : Wave X} {x y : X} {a b c t : ℝ}


theorem mass_prod (u v : Wave X) :
    mass (prod u v) ≤ 2*(∑ i, ‖prod (ann i u) v‖^2) +
      2*(∑ i, ‖prod (ann i v) u‖^2) := by
  rw [mass,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [deriv,prod_comm u (ann x v)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans ?_
  nlinarith only [sq_nonneg (‖prod (ann x u) v‖-‖prod (ann x v) u‖)]

theorem mass_step
    (ih : ∀ {d e : ℕ} {u v : Wave X}, Cap d u → Cap e v → d+e ≤ j →
      ‖prod u v‖^2 ≤ 25^j*‖u‖^2*‖v‖^2)
    (h : Cap d u) (k : Cap e v) (hde : d+e ≤ j+1) :
    (∑ i, ‖prod (ann i u) v‖^2) ≤ (d:ℝ)*25^j*‖u‖^2*‖v‖^2 := by
  cases d with
  | zero => simp [h.empty]
  | succ d =>
    refine (sum_le_sum (fun i _ => ih (h.lower i) k (by omega))).trans ?_
    rw [←sum_mul,←mul_sum]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.mass_le
      (by positivity : (0:ℝ) ≤ 25^j)) (sq_nonneg ‖v‖)).trans_eq (by ring)

theorem degree (hj : j ≤ 8) (h : Cap d u) (k : Cap e v) (hde : d+e ≤ j) :
    ‖prod u v‖^2 ≤ 25^j*‖u‖^2*‖v‖^2 := by
  have hz (u v : Wave X) : ‖prod u v 0‖^2 ≤ ‖u‖^2*‖v‖^2 := by
    rw [vac,norm_mul,mul_pow]
    gcongr <;> apply component_le
  induction j generalizing d e u v with
  | zero =>
    have hd : d = 0 := by omega
    have he : e = 0 := by omega
    subst d e
    refine (norm_mass _).trans ?_
    simpa only [mass,deriv,h.empty,k.empty,map_zero,LinearMap.zero_apply,
      add_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      sum_const_zero,pow_zero,one_mul] using hz u v
  | succ j ih =>
    have ha := mass_step (ih (by omega)) h k hde
    have hb := mass_step (ih (by omega)) k h (by omega)
    have hc : (d:ℝ)+e ≤ 8 := by exact_mod_cast hde.trans hj
    have hp : (1:ℝ) ≤ 25^j := one_le_pow₀ (by norm_num)
    have hu : 1 + 2*((d:ℝ)+e)*25^j ≤ 25^(j+1) := by
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 25^j),hp]
    linarith only [norm_mass (prod u v),hz u v,mass_prod u v,ha,hb,
      mul_le_mul_of_nonneg_right hu (mul_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖v‖))]

theorem small_prod (h : Cap 4 u) (k : Cap 4 v) :
    ‖prod u v‖ ≤ 400000*‖u‖*‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (degree (j:=8) le_rfl h k le_rfl).trans ?_
  rw [mul_pow,mul_pow]
  gcongr; norm_num

end Graft
end Moat
