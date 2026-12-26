module

public import Moat.AxisDecay
public import Moat.Disk
public import Moat.Chord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Uniform Taylor comparison near the two exact intersections
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

namespace Mid

theorem cos_slope (x y : ℝ) : ∃ c : ℝ, |c-y| ≤ |x-y| ∧
    cos x - cos y = -sin c * (x-y) := by
  rcases lt_trichotomy x y with he|he|he
  · obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope cos (fun z => -sin z) he
      continuous_cos.continuousOn (fun z _ => hasDerivAt_cos z)
    have hh := (eq_div_iff (sub_ne_zero.mpr he.ne')).mp h
    refine ⟨c,?_,by linarith⟩
    rw [abs_of_neg (sub_neg.mpr hc.2),abs_of_neg (sub_neg.mpr he)]
    linarith [hc.1]
  · exact ⟨x,by simp,by simp [he]⟩
  · obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope cos (fun z => -sin z) he
      continuous_cos.continuousOn (fun z _ => hasDerivAt_cos z)
    refine ⟨c,?_,((eq_div_iff (sub_ne_zero.mpr he.ne')).mp h).symm⟩
    rw [abs_of_pos (sub_pos.mpr hc.1),abs_of_pos (sub_pos.mpr he)]
    linarith [hc.2]

theorem cos_taylor (x y : ℝ) :
    |cos x - cos y - -sin y * (x-y)| ≤ (x-y)^2 := by
  obtain ⟨c,hc,h⟩ := cos_slope x y
  rw [h,←sub_mul,neg_sub_neg,abs_mul,abs_sub_comm (sin y),←sq_abs, sq]
  exact mul_le_mul_of_nonneg_right ((abs_sin_sub_sin_le c y).trans hc) (abs_nonneg _)

def linear (c v : Momentum) := -sin c.1 * v.1 + -sin c.2 * v.2

theorem taylor (k c : Momentum) (hc : g c = 0) :
    |g k - linear c (k-c)| ≤ 2*‖k-c‖^2 := by
  have he : g k - linear c (k-c) = (cos k.1 - cos c.1 - -sin c.1*(k.1-c.1)) +
      (cos k.2 - cos c.2 - -sin c.2*(k.2-c.2)) := by
    simp only [g,linear,Prod.fst_sub,Prod.snd_sub] at hc ⊢
    linarith
  rw [he]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (dx_le (k-c)) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (dy_le (k-c)) 2
  rw [sq_abs] at h₁ h₂
  exact (abs_add_le _ _).trans ((add_le_add (cos_taylor _ _) (cos_taylor _ _)).trans
    ((add_le_add h₁ h₂).trans (by linarith)))

theorem short_edge (x y z : ℝ) :
    √(x^2+z^2) ≤ √(y^2+z^2) + |x-y| := by
  rw [sqrt_le_left (by positivity),add_sq,sq_sqrt (by positivity),sq_abs]
  have h : |y| ≤ √(y^2+z^2) := abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hh := mul_le_mul_of_nonneg_right h (abs_nonneg (x-y))
  rw [←abs_mul] at hh
  linarith [le_abs_self (y*(x-y))]

theorem length_diff (x y z w : ℝ) :
    |√(x^2+y^2) - √(z^2+w^2)| ≤ |x-z| + |y-w| := by
  have h₁ := short_edge x z y
  have h₂ := short_edge y w z
  have h₃ := short_edge z x y
  have h₄ := short_edge w y z
  rw [add_comm (y^2),add_comm (w^2)] at h₂ h₄
  rw [abs_sub_comm z] at h₃
  rw [abs_sub_comm w] at h₄
  rw [abs_le]
  constructor <;> linarith

theorem center_zero {q : Momentum} (hq : q ∈ curve) (d : Bool) : g (center q d) = 0 := by
  have hh : g q = 0 := hq.2.2
  cases d
  · simp [g,center,Q]
  · simpa [center,g] using hh

theorem center_other (q : Momentum) (d : Bool) : Q-q-center q d = center q (!d) := by
  cases d <;> simp [center]

theorem linear_center (q k : Momentum) (d : Bool) :
    √((linear (center q d) (k-center q d))^2 +
       (linear (center q (!d)) (Q-q-k-center q (!d)))^2) = linLength q (k-center q d) := by
  have h : Q-q-k-center q (!d) = -(k-center q d) := by rw [←center_other]; abel
  rw [h,linLength]
  congr 1
  cases d <;> simp [center,Q,linear,slopeY] <;> ring

theorem pair_taylor {q : Momentum} (hq : q ∈ curve) (k : Momentum) (d : Bool) :
    |radius q k - linLength q (k-center q d)| ≤ 4 * ‖k-center q d‖^2 := by
  rw [←linear_center q k d,radius,h₂]
  apply (length_diff _ _ _ _).trans
  have hu := taylor k _ (center_zero hq d)
  have hv := taylor (Q-q-k) _ (center_zero hq (!d))
  have h : Q-q-k-center q (!d) = -(k-center q d) := by rw [←center_other]; abel
  apply (add_le_add hu hv).trans
  rw [h,norm_neg]
  linarith

theorem lin_bound {q v : Momentum} (hj : 0 < J q) :
    ‖v‖ ≤ 2 * linLength q v / J q := by
  have h₁ : |v.1| ≤ linLength q v := abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h₂ : |slopeY q v| ≤ linLength q v := abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have h₃ : |v.2| * J q ≤ |slopeY q v| + |v.1| := by
    have h := abs_sub (slopeY q v) (sin q.1 * v.1)
    rw [slopeY,add_sub_cancel_left,abs_mul,abs_mul] at h
    rw [J,mul_comm,slopeY]
    exact h.trans (add_le_add_right (mul_le_of_le_one_left
      (abs_nonneg _) (abs_sin_le_one _)) _)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  constructor <;> rw [le_div_iff₀ hj] <;>
    linarith [mul_le_of_le_one_right (abs_nonneg v.1) (J_le q),abs_nonneg v.1]

theorem ellipse_close {q c k : Momentum} {r : ℝ} (hj : 0 < J q)
    (hk : k ∈ ellipse q c r) : ‖k-c‖ ≤ 2*r/J q :=
  (lin_bound hj).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk (by norm_num)) hj.le)

theorem center_distance (q : Momentum) : J q ≤ ‖center q false - center q true‖ := by
  have h := dy_le (center q false - center q true)
  exact (abs_sin_le_abs (x := q.2)).trans (by simpa [center,Q] using h)

end Mid
end LZ
end Moat
