module

public import Moat.Cloud

/-! # An exact spectral multiplier and its real kernel
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Cloud
open Moat.Chords Moat.Spectral Moat.Across Moat.Aperture Moat.Localized
variable {L : ℕ} [NeZero L] {Z Y : Finset (Site L)} {d t r a b : ℝ}
    {k l q z : Site L} {f g : Site L → ℝ}


def brick (Z : Finset (Site L)) (x y : Site L) : ℂ :=
  ((volume L:ℂ)/Z.card)*kernel Z x y

def K (Z Y : Finset (Site L)) (x y : Site L) : ℝ :=
  (packet (plateau Z Y) x y).re

theorem base_eq (Z : Finset (Site L)) (x y : Site L) :
    packet (base Z) x y = kernel Z x y := by
  simp [packet,base,kernel,apply_ite Complex.ofReal,ite_mul]

theorem avg_packet (Z : Finset (Site L)) (f : Site L → ℝ) (x y : Site L) :
    packet (avg Z f) x y = brick Z x y * packet f x y := by
  simp only [packet,avg,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,
    div_mul_eq_mul_div,←sum_div,sum_mul,brick,kernel,mul_div_assoc,div_mul_eq_mul_div]
  have hv := volume_pos L
  rw [sum_comm,←mul_div_assoc,div_mul_eq_mul_div]
  congr 1
  conv => rhs;lhs;rw [mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight z) _ _ ?_
  intro k
  simp only [Equiv.subRight_apply]
  have he := product_outer z (k-z) x y
  rw [add_sub_cancel] at he
  have hh : (volume L:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [show (f (k-z):ℂ)*plane k x*conj (plane k y) =
    (f (k-z):ℂ)*outer k x y by rw [outer];ring]
  rw [show outer k x y = (volume L:ℂ) * (outer z x y * outer (k-z) x y)
    by rw [he,mul_inv_cancel_left₀ hh]]
  simp only [outer]
  ring

theorem soften_packet (Z : Finset (Site L)) (f : Site L → ℝ) (j : ℕ) (x y : Site L) :
    packet (soften Z f j) x y = brick Z x y ^ j * packet f x y := by
  induction j with
  | zero => simp [soften]
  | succ j ih =>
    rw [soften,avg_packet,ih,pow_succ']
    ring

theorem kernel_real (h : Reflects Z) (x y : Site L) :
    conj (kernel Z x y) = kernel Z x y := by
  rw [kernel,map_sum]
  refine sum_nbij' (fun k => -k) (fun k => -k) (fun k => h k) (fun k => h k)
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) ?_
  intro k _
  simp only [plane,phase_comm (-k),phase_neg,phase_comm x k,phase_comm y k,map_div₀,map_natCast,
    map_mul,starRingEnd_self_apply]

theorem kernel_formula (hZ : Reflects Z) (hY : Reflects Y) (x y : Site L) :
    (K Z Y x y:ℂ) = brick Z x y ^ 4 * kernel Y x y := by
  rw [K,plateau,soften_packet,base_eq]
  exact (Complex.conj_eq_iff_re.mp (by simp [brick,map_div₀,kernel_real hZ,kernel_real hY]))

end Cloud
end Moat
