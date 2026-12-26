module

public import Moat.JetPair

/-! # First differences of the corrected radial height at fixed total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Jet
open Moat.Chords Moat.SpanPair Moat.Cloud Moat.Pane Moat.Across Moat.Spectral

variable {L : ℕ} [NeZero L] {k q p l z i : Site L} {x y w : ZMod L}
    {u v ρ τ t r d h A B : ℝ} {Z : Finset (Site L)}
    {f m : Site L → ℝ}

variable {δ : ℝ}


open Moat.Track Moat.Localized Moat.Dual Moat.Aperture
variable {H : ℕ} {Y S R : Finset (Site L)} {P : Site L}
    {W : Site L → Site L → Site L → ℝ}


open Moat.Opposite

omit [NeZero L] in
theorem sin_diff (x y : ZMod L) :
    |s x-s y| ≤ stepDist x y*(|c y|+stepDist x y) := by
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
  have he : s x-s y = -q*c y - p/2*s y := by
    unfold p q
    linear_combination (s y/2) * cs x + (s y/2-s x) * cs y
  rw [he,mul_add]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_neg];exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (s_range _)).trans hp

variable {k' q' : Site L}

def spin (k q : Site L) := s q.1 * s k.1

omit [NeZero L] in
theorem spin_bound (k q : Site L) : |spin k q| ≤ 1 := by
  rw [spin,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (s_range _)).trans (s_range _)

omit [NeZero L] in
theorem spin_move (k q k' q' : Site L) :
    |spin k' q'-spin k q| ≤ gap k' k+gap q' q := by
  unfold spin
  refine (abs_sub_le _ (s q'.1*s k.1) _).trans ?_
  rw [←mul_sub,←sub_mul,abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (s_range _)).trans
    ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (step_nonneg ..))))
    ((mul_le_of_le_one_right (abs_nonneg _) (s_range _)).trans
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (step_nonneg ..))))

theorem c_of_sum (x y : ZMod L) : c y = c (x+y)*c x + s (x+y)*s x := by
  have he := c_sum (x+y) (-x)
  rw [show x+y+-x = y by abel,(invert _).1,(invert _).2] at he
  linear_combination he

theorem cancel_normal (he : k'+q'=k+q) (hk : |c k.1| ≤ 10*τ)
    (hx : gap k' k ≤ τ) :
    |c q'.1-c q.1 + spin k q*(c k'.1-c k.1)| ≤ 21*τ*gap k' k := by
  have hp : k'.1+q'.1 = k.1+q.1 := congrArg Prod.fst he
  have ht := (gap_nonneg k' k).trans hx
  have ha : c q'.1-c q.1 + spin k q*(c k'.1-c k.1) =
      c k.1*c q.1*(c k'.1-c k.1)+s (k.1+q.1)*(s k'.1-s k.1) := by
    have hh := c_of_sum k'.1 q'.1
    rw [hp] at hh
    unfold spin
    linear_combination hh - c_of_sum k.1 q.1 +
      (c k'.1-c k.1) * c_sum k.1 q.1
  have hd : stepDist k'.1 k.1 ≤ gap k' k := le_add_of_nonneg_right (step_nonneg ..)
  rw [ha]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_mul (s _)]
  have h₁ := (mul_le_of_le_one_right (abs_nonneg _) (c_range q.1)).trans hk
  have h₂ := (le_add_of_nonneg_right (abs_nonneg _)).trans hd
  have h₃ := (sin_diff k'.1 k.1).trans
    (mul_le_mul hd (add_le_add hk (hd.trans hx)) (add_nonneg (abs_nonneg _) (step_nonneg ..)) (gap_nonneg ..))
  exact (add_le_add (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity))
    ((mul_le_of_le_one_left (abs_nonneg _) (s_range _)).trans h₃)).trans_eq (by ring)

def Region (τ : ℝ) (k q : Site L) :=
  |c k.1| ≤ 10*τ ∧ |s k.2| ≤ 40*τ ∧ |s q.2| ≤ 40*τ ∧
    height k ≤ 5*τ ∧ τ/4 ≤ |s q.2|

omit [NeZero L] in
theorem vertical (hx : gap k' k ≤ τ) (hk : |s k.2| ≤ 40*τ) :
    |c k'.2-c k.2| ≤ 41*τ*gap k' k := by
  have hd : stepDist k'.2 k.2 ≤ gap k' k := le_add_of_nonneg_left (step_nonneg ..)
  exact (cos_diff ..).trans ((mul_le_mul hd (add_le_add hk (hd.trans hx))
    (add_nonneg (abs_nonneg _) (step_nonneg ..)) (gap_nonneg ..)).trans_eq (by ring))

theorem num_move (hc : Region τ k q) (he : k'+q'=k+q)
    (hx : gap k' k ≤ τ) (hy : gap q' q ≤ τ) :
    |numerator k' q'-numerator k q| ≤ 100*τ*(gap k' k+gap q' q) := by
  have ht := (gap_nonneg k' k).trans hx
  have ha := cancel_normal he hc.1 hx
  have hb := vertical hy hc.2.2.1
  have hd : |spin k q*(c k'.2-c k.2)| ≤ 41*τ*gap k' k := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (spin_bound ..)).trans (vertical hx hc.2.1)
  have hv : |(spin k' q'-spin k q)*G k'| ≤ (gap k' k+gap q' q)*(6*τ) := by
    rw [abs_mul,abs_G]
    exact mul_le_mul (spin_move ..) (by linarith only [change_g k' k,hx,hc.2.2.2.1])
      (height_nonneg _) (add_nonneg (gap_nonneg ..) (gap_nonneg ..))
  rw [show numerator k' q'-numerator k q =
    c q'.1-c q.1+spin k q*(c k'.1-c k.1) + (c q'.2-c q.2) +
    spin k q*(c k'.2-c k.2) + (spin k' q'-spin k q)*G k' by
      unfold numerator normal spin G;ring]
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add ha hb)) hd)) hv).trans ?_)
  linarith only [mul_nonneg ht (gap_nonneg k' k),mul_nonneg ht (gap_nonneg q' q)]

def Domain (r τ : ℝ) (P q : Site L) :=
  Region τ (P-q) q ∧ |numerator (P-q) q| ≤ 1000*r*τ

omit [NeZero L] in
theorem Region.mono (hc : Chart d τ t k q) (hs : Scale L h t r d τ δ)
    (hx : gap k' k ≤ 4*r) (hy : gap q' q ≤ 4*r) : Region τ k' q' := by
  have hτ := hs.tau
  have hd := hs.dpos
  have h₀ : d ≤ 1/8 := by linarith only [hs.ratio,hs.angle,hs.small]
  have h₁ := axis hc.1 (hs.low.trans (by linarith)) hc.2.2.1
  have h₂ : |c k'.1-c k.1| ≤ 4*r :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (step_nonneg ..)).trans hx)
  have h₃ := abs_le.mp ((abs_abs_sub_abs_le ..).trans ((sine_gap k' k).trans hx))
  have h₄ := abs_le.mp ((abs_abs_sub_abs_le ..).trans ((sine_gap q' q).trans hy))
  have hr := hs.factor.trans hs.ratio
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [h₀,h₁,h₂,h₃,h₄,hr,hs.low,hτ,hs.ratio,
    hc.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2,change_g k' k,hx,
    (abs_le.mp ((abs_abs_sub_abs_le ..).trans h₂)).2,mul_le_mul_of_nonneg_right h₀ hd.le]

theorem domain (hc : Chart d τ t (P-q) q) (hs : Scale L h t r d τ δ)
    (hy : gap q' q ≤ r) : Domain r τ P q' := by
  have hx : gap (P-q') (P-q) ≤ 4*r := by
    have hh := back_gap P (P-q') q
    rw [sub_sub_cancel] at hh
    linarith only [hh,hy]
  have hh := hs.factor.trans hs.ratio
  have hr := hs.rpos
  have h₀ := Region.mono hc hs (k':=P-q) (q':=q)
    (by rw [gap_zero];positivity) (by rw [gap_zero];positivity)
  refine ⟨Region.mono hc hs hx (by linarith only [hy,hr]),?_⟩
  have hm := num_move (k':=P-q') (q':=q') h₀ (by abel) (by linarith only [hh,hx,hr])
    (by linarith only [hh,hy,hr])
  have ht := hs.tau
  have hv := (abs_le.mp ((abs_abs_sub_abs_le ..).trans hm)).2
  linarith only [num_bound (P-q) q,hc.1,hc.2.1,hs.upper,hv,
    mul_le_mul_of_nonneg_left hx ht.le,mul_le_mul_of_nonneg_left hy ht.le,
    mul_nonneg hr.le ht.le]

end Jet
end Moat
