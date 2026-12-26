module

public import Moat.Spline

/-! # Second order cancellation of the relative displacement at tangencies
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Window

def prod (d a b m v : ℝ) := psi d a (m+v) * psi d b (m-v)
def slope (d a b m v : ℝ) :=
  jet d a (m+v) * psi d b (m-v) - psi d a (m+v) * jet d b (m-v)
def sym (d a b m v : ℝ) := (prod d a b m v + prod d a b m (-v))/2

theorem prod_lip {d : ℝ} (hd : 0 < d) (a b m n v : ℝ) :
    |prod d a b m v - prod d a b n v| ≤ 8 * |m-n| / d := by
  have he := psi_lip hd a (m+v) (n+v)
  have hf := psi_lip hd b (m-v) (n-v)
  rw [add_sub_add_right_eq_sub] at he
  rw [sub_sub_sub_cancel_right] at hf
  have hx := mul_le_mul he (psi_abs d b (m-v)) (abs_nonneg _) (by positivity)
  have hy := mul_le_mul (psi_abs d a (n+v)) hf (abs_nonneg _) (by norm_num)
  rw [←abs_mul,abs_le] at hx hy
  unfold prod
  simp only [div_eq_mul_inv] at hx hy ⊢
  rw [abs_le];constructor <;> linarith only [hx,hy]

theorem prod_error {d : ℝ} (hd : 0 < d) (a b m v w : ℝ) :
    |prod d a b m w - prod d a b m v - slope d a b m v * (w-v)| ≤
      22 * (w-v)^2/d^2 := by
  have hx := mul_le_mul (psi_error d a (m+v) (m+w)) (psi_abs d b (m-v))
    (abs_nonneg _) (by positivity)
  have hy := mul_le_mul (psi_abs d a (m+v)) (psi_error d b (m-v) (m-w))
    (abs_nonneg _) (by norm_num)
  have hz := mul_le_mul (psi_lip hd a (m+w) (m+v)) (psi_lip hd b (m-w) (m-v))
    (abs_nonneg _) (by positivity)
  rw [add_sub_add_left_eq_sub,←abs_mul,abs_le] at hx
  rw [sub_sub_sub_cancel_left,←abs_mul,abs_le] at hy
  rw [add_sub_add_left_eq_sub,sub_sub_sub_cancel_left,abs_sub_comm v w,div_mul_div_comm,
    ←sq, mul_pow,sq_abs,←sq,←abs_mul,abs_le] at hz
  unfold prod slope
  simp only [div_eq_mul_inv] at hx hy hz ⊢
  rw [abs_le]
  constructor <;> linarith only [hx,hy,hz]

theorem sym_lip {d : ℝ} (hd : 0 < d) (a b m n v : ℝ) :
    |sym d a b m v - sym d a b n v| ≤ 8 * |m-n| / d := by
  have hx := abs_le.mp (prod_lip hd a b m n v)
  have hy := abs_le.mp (prod_lip hd a b m n (-v))
  unfold sym
  rw [abs_le];constructor <;> linarith only [hx,hy]

theorem sym_error {d : ℝ} (hd : 0 < d) (a b m v w : ℝ) :
    |sym d a b m w - sym d a b m v -
      ((slope d a b m v - slope d a b m (-v))/2)*(w-v)| ≤ 22/d^2 * (w-v)^2 := by
  have hx := abs_le.mp (prod_error hd a b m v w)
  have hy := abs_le.mp (prod_error hd a b m (-v) (-w))
  unfold sym
  simp only [div_eq_mul_inv] at hx hy ⊢
  rw [abs_le];constructor <;> linarith only [hx,hy]

theorem sym_even (d a b m v : ℝ) : sym d a b m (-v) = sym d a b m v := by
  simp [sym,add_comm]

theorem even_sq {F J : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ v, F (-v) = F v) (he' : ∀ v w, |F w - F v - J v * (w-v)| ≤ C*(w-v)^2)
    (v w : ℝ) : |F v - F w| ≤ 3*C * |v^2-w^2| := by
  have hp (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
      |F x - F y| ≤ 3*C * |x^2-y^2| := by
    have hj := he' x (-x)
    rw [he,sub_self,zero_sub,abs_neg,abs_mul,show -x-x = -(2*x) by ring,
      abs_neg,abs_of_pos (show 0 < 2*x by positivity),neg_sq] at hj
    have hh : |J x| ≤ 2*C*x := by
      apply le_of_mul_le_mul_right _ (show 0 < 2*x by positivity)
      exact hj.trans_eq (by ring)
    have hm := mul_le_mul_of_nonneg_right hh (abs_nonneg (y-x))
    rw [←abs_mul,abs_le] at hm
    have hb := abs_le.mp (he' x y)
    have ha : (y-x)^2 ≤ (x+y) * |y-x| := by
      rw [←sq_abs,sq]
      exact mul_le_mul_of_nonneg_right (by rw [abs_le];constructor <;> linarith) (abs_nonneg _)
    rw [sq_sub_sq,abs_mul,abs_sub_comm x y,abs_of_pos (show 0 < x+y by positivity),abs_le]
    constructor <;> linarith only [hb,hm,mul_le_mul_of_nonneg_left ha hC,
      mul_nonneg (mul_nonneg hC hy) (abs_nonneg (y-x))]
  have haa (x : ℝ) : F x = F |x| := by
    rcases le_total x 0 with hh|hh
    · rw [abs_of_nonpos hh,he]
    · rw [abs_of_nonneg hh]
  rw [haa v, haa w, ←sq_abs v,←sq_abs w]
  rcases (abs_nonneg v).eq_or_lt with hv|hv
  · rcases (abs_nonneg w).eq_or_lt with hw|hw
    · rw [←hv,←hw];simp
    · rw [abs_sub_comm (F _),abs_sub_comm (_^2)]
      exact hp _ _ hw (abs_nonneg _)
  exact hp _ _ hv (abs_nonneg _)

theorem sym_stable {d : ℝ} (hd : 0 < d) (a b m n v w : ℝ) :
    |sym d a b m v - sym d a b n w| ≤ 8*|m-n|/d + 66*|v^2-w^2|/d^2 := by
  refine (abs_sub_le _ (sym d a b n v) _).trans (add_le_add (sym_lip hd a b m n v) ?_)
  exact (even_sq (C := 22/d^2) (J := fun x => (slope d a b n x - slope d a b n (-x))/2)
    (by positivity) (sym_even d a b n) (sym_error hd a b n) v w).trans_eq (by ring)

end Window
end Moat
