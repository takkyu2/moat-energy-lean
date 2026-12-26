module

public import Moat.SpanFit

/-! # Horizontal and tangential costs for a shift of the total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace SpanPair
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}

open Moat.Opposite
variable {k' l' : Site L} {τ w a b : ℝ}


def dist (τ : ℝ) (P Q : Site L) := stepDist P.1 Q.1 + τ*stepDist P.2 Q.2

omit [NeZero L] in
theorem dist_nonneg (h : 0 ≤ τ) (P Q : Site L) : 0 ≤ dist τ P Q :=
  add_nonneg (step_nonneg ..) (mul_nonneg h (step_nonneg ..))

omit [NeZero L] in
theorem dist_zero (τ : ℝ) (P : Site L) : dist τ P P = 0 := by
  simp [dist,stepDist]

omit [NeZero L] in
theorem dist_comm (τ : ℝ) (P Q : Site L) : dist τ P Q = dist τ Q P := by
  unfold dist stepDist
  rw [abs_sub_comm (c P.1),abs_sub_comm (s P.1),abs_sub_comm (c P.2),abs_sub_comm (s P.2)]

omit [NeZero L] in
theorem dist_tri (h : 0 ≤ τ) (P Q R : Site L) :
    dist τ P R ≤ dist τ P Q + dist τ Q R := by
  have he (x y z : ZMod L) : stepDist x z ≤ stepDist x y + stepDist y z := by
    unfold stepDist
    linarith only [abs_sub_le (c x) (c y) (c z),abs_sub_le (s x) (s y) (s z)]
  unfold dist
  rw [add_add_add_comm (stepDist P.1 Q.1),←mul_add]
  exact add_le_add (he ..) (mul_le_mul_of_nonneg_left (he ..) h)

theorem dist_rotate (h : 0 ≤ τ) (P Q R : Site L) :
    dist τ (P+R) (Q+R) ≤ 2*dist τ P Q := by
  unfold dist
  rw [mul_add,mul_left_comm 2 τ]
  exact add_le_add (rotation ..) (mul_le_mul_of_nonneg_left (rotation ..) h)

omit [NeZero L] in
theorem components (h : 0 < τ) {P Q : Site L} (hh : dist τ P Q ≤ a) :
    stepDist P.1 Q.1 ≤ a ∧ stepDist P.2 Q.2 ≤ a/τ :=
  ⟨(le_add_of_nonneg_right (mul_nonneg h.le (step_nonneg ..))).trans hh,
    (le_div_iff₀' h).mpr ((le_add_of_nonneg_left (step_nonneg ..)).trans hh)⟩

omit [NeZero L] in
theorem gap_le (h : 0 < τ) (h' : τ ≤ 1) {P Q : Site L} (hh : dist τ P Q ≤ a) :
    gap P Q ≤ a/τ := by
  rw [le_div_iff₀' h,gap,mul_add]
  exact (add_le_add_left (mul_le_of_le_one_left (step_nonneg ..) h') _).trans hh

omit [NeZero L] in
theorem dist_mono (h : r ≤ τ) (P Q : Site L) : dist r P Q ≤ dist τ P Q :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right h (step_nonneg ..))

omit [NeZero L] in
theorem cos_diff (x y : ZMod L) :
    |c x-c y| ≤ stepDist x y*(|s y|+stepDist x y) := by
  let p := (c x-c y)^2+(s x-s y)^2
  let q := (c x-c y)*s y-(s x-s y)*c y
  have hp : |p/2| ≤ stepDist x y*stepDist x y := by
    rw [abs_of_nonneg (by unfold p;positivity : 0 ≤ p/2)]
    unfold p stepDist
    rw [←sq,add_sq,sq_abs,sq_abs]
    linarith only [sq_nonneg (c x-c y),sq_nonneg (s x-s y),
      mul_nonneg (abs_nonneg (c x-c y)) (abs_nonneg (s x-s y))]
  have hq : |q| ≤ stepDist x y := by
    refine (abs_sub ..).trans (add_le_add ?_ (abs_factor ..))
    rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (s_range _)
  have he : c x-c y = q*s y - p/2*c y := by
    unfold p q
    linear_combination (c y/2) * cs x + (c y/2-c x) * cs y
  rw [he,mul_add]
  refine (abs_sub ..).trans (add_le_add ?_ ((abs_factor ..).trans hp))
  rw [abs_mul];exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)

omit [NeZero L] in
theorem slide (h : 0 < τ) (hk : |s k.2| ≤ b*τ) (hτ : a ≤ τ^2)
    (hp : dist τ q k ≤ a) :
    height q ≤ height k + (2+b)*a := by
  have hx := components h hp
  have ha := (dist_nonneg h.le ..).trans hp
  have hd : stepDist q.2 k.2 ≤ τ := hx.2.trans
    ((div_le_iff₀ h).mpr (by linarith only [hτ]))
  have hy : |c q.2-c k.2| ≤ (1+b)*a := by
    refine (cos_diff ..).trans ((mul_le_mul hx.2 (add_le_add hk hd)
      (add_nonneg (abs_nonneg _) (step_nonneg ..)) (by positivity)).trans_eq ?_)
    field_simp;ring
  have h₁ : |c q.1-c k.1| ≤ a := (le_add_of_nonneg_right (abs_nonneg _)).trans hx.1
  change |c q.1+c q.2-1| ≤ |c k.1+c k.2-1| + _
  refine (abs_sub_le _ (c k.1+c k.2) _).trans ?_
  rw [add_sub_add_comm]
  linarith only [(abs_add_le ..).trans (add_le_add h₁ hy)]

end SpanPair
end Moat
