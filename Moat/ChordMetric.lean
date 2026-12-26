module

public import Moat.BalancedChord

/-! # Stable chord data when the total momentum also varies
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Chords

variable {L : ℕ} [NeZero L]

def stepDist (x y : ZMod L) := |c x - c y| + |s x - s y|
def gap (k q : Site L) := stepDist k.1 q.1 + stepDist k.2 q.2
def height (k : Site L) := |g (momentum k)|
def radius (k q : Site L) := height k + height q

omit [NeZero L] in
theorem step_nonneg (x y : ZMod L) : 0 ≤ stepDist x y := by unfold stepDist; positivity
omit [NeZero L] in
theorem gap_nonneg (k q : Site L) : 0 ≤ gap k q :=
  add_nonneg (step_nonneg ..) (step_nonneg ..)
omit [NeZero L] in
theorem height_nonneg (k : Site L) : 0 ≤ height k := abs_nonneg _
omit [NeZero L] in
theorem radius_nonneg (k q : Site L) : 0 ≤ radius k q :=
  add_nonneg (height_nonneg _) (height_nonneg _)
omit [NeZero L] in
theorem gap_zero (k : Site L) : gap k k = 0 := by simp [gap,stepDist]
omit [NeZero L] in
theorem gap_comm (k q : Site L) : gap k q = gap q k := by
  unfold gap stepDist
  rw [abs_sub_comm (c k.1),abs_sub_comm (s k.1),abs_sub_comm (c k.2),abs_sub_comm (s k.2)]
omit [NeZero L] in
theorem gap_tri (k q p : Site L) : gap k p ≤ gap k q + gap q p := by
  unfold gap stepDist
  linarith only [abs_sub_le (c k.1) (c q.1) (c p.1),abs_sub_le (s k.1) (s q.1) (s p.1),
    abs_sub_le (c k.2) (c q.2) (c p.2),abs_sub_le (s k.2) (s q.2) (s p.2)]

theorem rotation (x y z : ZMod L) : stepDist (x+z) (y+z) ≤ 2*stepDist x y := by
  have he (X Y : ℝ) (h : |Y| ≤ 1) : |X * Y| ≤ |X| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  rw [stepDist,stepDist,c_sum,c_sum,(trig_sum _ _).2,(trig_sum _ _).2]
  have ha := abs_le.mp (he (c x-c y) (c z) (c_range z))
  have hb := abs_le.mp (he (c x-c y) (s z) (s_range z))
  have hc := abs_le.mp (he (s x-s y) (c z) (c_range z))
  have hd := abs_le.mp (he (s x-s y) (s z) (s_range z))
  rw [two_mul]
  exact add_le_add (by rw [abs_le];constructor <;> linarith only [ha,hd])
    (by rw [abs_le];constructor <;> linarith only [hb,hc])

theorem gap_shift (k q p : Site L) : gap (k+p) (q+p) ≤ 2*gap k q := by
  rw [gap,gap,mul_add]
  exact add_le_add (rotation ..) (rotation ..)

theorem gap_tiny {t : ℝ} (k : Site L) {z : Site L} (h : Tiny t z) :
    gap (k+z) k ≤ 4*t := by
  have he (x z : ZMod L) (hz : |angle z| ≤ t) : stepDist (x+z) x ≤ 2*t := by
    rw [stepDist,two_mul]
    exact add_le_add ((trig_step ..).1.trans hz) ((trig_step ..).2.trans hz)
  rw [gap,show 4*t = 2*t + 2*t by ring]
  exact add_le_add (he _ _ h.1) (he _ _ h.2)

omit [NeZero L] in
theorem change_g (k l : Site L) : height k ≤ height l + gap k l := by
  change |c k.1 + c k.2 - 1| ≤ |c l.1 + c l.2 - 1| + _
  unfold gap stepDist
  have hh (a : ℝ) : -|a| ≤ a ∧ a ≤ |a| := abs_le.mp le_rfl
  rw [abs_le]
  constructor <;> linarith only [hh (c l.1+c l.2-1),hh (c k.1 - c l.1),hh (c k.2 - c l.2),
    abs_nonneg (s k.1-s l.1),abs_nonneg (s k.2-s l.2)]

variable {δ d σ u v t : ℝ} {k l k' l' : Site L}

omit [NeZero L] in
theorem gate_delta (hδ : 0 < δ) (hd : 0 < d) (hσ : σ^2 = 1) (hu : Center δ d u)
    (hg : gap k k' ≤ t) (ht : t < δ) :
    |gate σ d u k - gate σ d u k'| ≤ 4*t/d := by
  apply gate_diff hδ hd hσ hu _ _ ht
  · exact le_trans (le_trans (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_right (step_nonneg _ _))) hg
  · exact le_trans (le_trans (le_add_of_nonneg_left (abs_nonneg _))
      (le_add_of_nonneg_right (step_nonneg _ _))) hg

omit [NeZero L] in
theorem pair_delta (hδ : 0 < δ) (hd : 0 < d) (hσ : σ^2 = 1)
    (hu : Center δ d u) (hv : Center δ d v)
    (hg : gap k k' ≤ t) (ht : t < δ) (l : Site L) :
    |pair σ d u v k l - pair σ d u v k' l| ≤ 4*t/d := by
  have hx := (gap_nonneg ..).trans hg
  have he := mul_le_mul (gate_delta hδ hd hσ hu hg ht)
    (gate_bound σ d v l) (abs_nonneg _) (by positivity)
  have hf := mul_le_mul (gate_bound σ d u l)
    (gate_delta hδ hd hσ hv hg ht) (abs_nonneg _) (by norm_num)
  rw [←abs_mul,abs_le] at he hf
  rw [pair,pair,abs_le]
  constructor <;> linarith only [he,hf]

def lip (d : ℝ) := 20000/d^2

omit [NeZero L] in
theorem lip_pos (hd : 0 < d) : 0 < lip d := by unfold lip;positivity

omit [NeZero L] in
theorem lip_big (hd : 0 < d) (hd' : d ≤ 1) :
    1/d ≤ lip d := by
  rw [lip,div_le_div_iff₀ hd (by positivity)]
  nlinarith

omit [NeZero L] in
theorem small_sum (hd : 0 < d) (hd' : d ≤ 1) (ht : 0 ≤ t) :
    6000*(3*t)/d^2 + 4*(3*t)/d ≤ lip d * t := by
  unfold lip
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hd' ht,ht]

theorem all_chords (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hd' : d ≤ δ)
    (hσ : σ^2 = 1) (hu : Center δ d u) (hv : Center δ d v)
    (k l k' l' : Site L) :
    |pair σ d u v k l - pair σ d u v k' l'| ≤
      lip d * (radius k l + radius k' l' + gap (k+l) (k'+l')) := by
  let t := radius k l + radius k' l' + gap (k+l) (k'+l')
  have hx := gap_nonneg (k+l) (k'+l')
  have ha := height_nonneg k
  have hb := height_nonneg l
  have hc := height_nonneg k'
  have he := height_nonneg l'
  have ht : 0 ≤ t := by unfold t radius;linarith only [ha,hb,hc,he,hx]
  change _ ≤ lip d * t
  by_cases hs : 200*(3*t) ≤ δ^2
  · let w := k+l + -l'
    have hw : gap w k' ≤ 2*gap (k+l) (k'+l') := by
      simpa only [add_neg_cancel_right] using gap_shift (k+l) (k'+l') (-l')
    have hg : gap w k' ≤ 3*t := by unfold t radius;linarith only [ha,hb,hc,he,hx,hw]
    have h₀ : 3*t < δ := by nlinarith only [hδ,hδ',hs]
    have hk : Thin (3*t) k := by
      change height k ≤ _
      unfold t radius;linarith only [ha,hb,hc,he,hx]
    have hl : Thin (3*t) l := by
      change height l ≤ _
      unfold t radius;linarith only [ha,hb,hc,he,hx]
    have hw' : Thin (3*t) w := by
      change height w ≤ _
      unfold t radius;linarith only [ha,hb,hc,he,hx,hw,change_g w k']
    have hl' : Thin (3*t) l' := by
      change height l' ≤ _
      unfold t radius;linarith only [ha,hb,hc,he,hx]
    have h₁ := precise_pair hδ hδ' hd hd' hσ (by positivity) hs
      hu hv hk hl hw' hl' (by dsimp only [w];abel)
    have h₂ := pair_delta hδ hd hσ hu hv hg h₀ l'
    exact (abs_sub_le ..).trans ((add_le_add h₁ h₂).trans (small_sum hd (hd'.trans hδ') ht))
  have h₃ := pow_le_pow_left₀ hd.le hd' 2
  refine (abs_sub ..).trans ((add_le_add (pair_bound ..) (pair_bound ..)).trans ?_)
  rw [lip,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h₃,ht,hs]

end Chords
end Moat
