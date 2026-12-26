module

public import Moat.PrismSmear

/-! # Two short arcs at fixed total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Prism

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L

omit [NeZero L] in
theorem safe (ht : t ≤ 1/100) (hk : Thin t k) (hx : |s k.2| ≤ 19/20) :
    3/10 ≤ c k.2 := by
  have h₀ : -(1/100) ≤ c k.2 := by
    linarith [(abs_le.mp hk.equation).1,(abs_le.mp (c_range k.1)).2]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at h₁
  by_contra! hn
  nlinarith only [cs k.2,h₁,mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr hn.le)]

omit [NeZero L] in
theorem chart {x y : ZMod L} (hc : 1/4 ≤ c x + c y) (hs : |s x-s y| ≤ p) :
    |c x-c y| ≤ 8*p := by
  have he : |(c x-c y)*(c x+c y)| = |(s x-s y)*(s x+s y)| := by
    rw [show (c x-c y)*(c x+c y) = -((s x-s y)*(s x+s y)) by
      linarith only [cs x,cs y],abs_neg]
  rw [abs_mul,abs_mul] at he
  have hh := mul_le_mul hs ((abs_add_le ..).trans (add_le_add (s_range x) (s_range y)))
    (abs_nonneg _) ((abs_nonneg _).trans hs)
  linarith only [he,hh,mul_le_mul_of_nonneg_left
    (hc.trans (le_abs_self _)) (abs_nonneg (c x-c y))]

def center (P : Site L) := √((1-c P.2)/2)

theorem two_arcs (ht : 3*t ≤ 1/100) (hp : t ≤ p^4)
    (hl : Thin (3*t) l) (hq : Thin t q) (hg : gap (l+q) P ≤ 12*t)
    (hx : |s l.2| ≤ 19/20) (hs : |s l.2 - s q.2| ≤ p^4) :
    |s l.2-center P| ≤ 4*p^2 ∨ |s l.2- -center P| ≤ 4*p^2 := by
  have hc : 1/4 ≤ c l.2+c q.2 := by
    linarith [safe ht hl hx,(abs_le.mp hq.equation).1,(abs_le.mp (c_range q.1)).2]
  have ha := mul_le_mul (c_range l.2) (chart hc hs) (abs_nonneg _) zero_le_one
  have hb := mul_le_mul (s_range l.2) hs (abs_nonneg _) zero_le_one
  rw [←abs_mul] at ha hb
  have hg' : |c (l.2+q.2)-c P.2| ≤ 12*t :=
    le_trans (le_trans (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left (step_nonneg ..))) hg
  rw [c_sum] at hg'
  have he : center P ^ 2 = (1-c P.2)/2 :=
    sq_sqrt (by linarith [(abs_le.mp (c_range P.2)).2])
  have hu : |(s l.2-center P)*(s l.2- -center P)| ≤ 16*p^4 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb,cs l.2,abs_le.mp hg',hp,he,
      show 0 ≤ p^4 by positivity]
  rw [abs_mul] at hu
  by_contra! hn
  have hm := (mul_le_mul_of_nonneg_right hn.1.le (show 0 ≤ 4*p^2 by positivity)).trans_lt
    (mul_lt_mul_of_pos_left hn.2 (lt_of_le_of_lt (by positivity) hn.1))
  linarith only [hu,hm]

end Prism
end Moat
