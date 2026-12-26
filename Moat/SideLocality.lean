module

public import Moat.SideExtension

/-! # The support of the extensions close to a low-energy pair
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Side
open Moat.Chords Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v : ℝ}


def Close (d u v : ℝ) (k l : Site L) :=
  |s k.2| ≤ 19/20 ∧ d + |s k.2-s l.2| ≤ 8*span d u v

omit [NeZero L] in
theorem raw_sine (hd : 0 < d) (hd' : d ≤ 1/1000) (hu : Good d u) (hv : Good d v)
    (he : pattern σ d u v k l ≠ 0) :
    |mid k.2 l.2| + |half k.2 l.2| ≤ 91/100 ∧ 2*|half k.2 l.2| ≤ 4*span d u v := by
  have hx (a : ℝ) (ha : Good d a) (p : Site L) (hp : panel σ d a p ≠ 0) :
      |s p.2| ≤ 91/100 := by linarith [(panel_active hd hp).2,ha.2,abs_sub_abs_le_abs_sub (s p.2) a]
  have hh : |s k.2| ≤ 91/100 ∧ |s l.2| ≤ 91/100 := by
    rcases linked hd he with ⟨hk,hl⟩|⟨hl,hk⟩
    · exact ⟨hx _ hu k hk,hx _ hv l hl⟩
    exact ⟨hx _ hv k hk,hx _ hu l hl⟩
  constructor
  · have hk := abs_le.mp hh.1
    have hl := abs_le.mp hh.2
    unfold mid half
    rcases abs_cases ((s k.2+s l.2)/2) with ⟨hm,_⟩|⟨hm,_⟩ <;>
      rcases abs_cases ((s k.2-s l.2)/2) with ⟨hv,_⟩|⟨hv,_⟩ <;> rw [hm,hv] <;> linarith
  linarith only [(separation hd he).2,(span_bounds hd hd' hu hv).1]

omit [NeZero L] in
theorem raw_close (hd : 0 < d) (hd' : d ≤ 1/1000) (hu : Good d u) (hv : Good d v)
    (he : pattern σ d u v k l ≠ 0) : Close d u v k l := by
  obtain ⟨hx,hy⟩ := raw_sine hd hd' hu hv he
  rw [half,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hy
  have hh := (span_bounds hd hd' hu hv).1
  have h₀ : s k.2 = mid k.2 l.2 + half k.2 l.2 := by unfold mid half;ring
  constructor
  · rw [h₀]
    exact (abs_add_le ..).trans (by linarith)
  linarith

theorem nearby (hσ : σ^2=1) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hu : Good d u) (hv : Good d v) (ht : 0 ≤ t) (ht' : 1000000*t ≤ d^2)
    (hk : Thin t k) (hl : Thin t l) (hk' : Thin t k') (hl' : Thin t l')
    (hg : gap (k+l) (k'+l') ≤ t) (he : pattern σ d u v k' l' ≠ 0) :
    Close d u v k l := by
  let w := k'+l' + -k
  have hw : gap w l ≤ 2*gap (k+l) (k'+l') := by
    rw [gap_comm (k+l)]
    simpa only [add_right_comm k l (-k),add_neg_cancel,zero_add] using
      gap_shift (k'+l') (k+l) (-k)
  have hw' : Thin (3*t) w := by
    change height w ≤ _
    change height l ≤ t at hl
    linarith [change_g w l]
  have hh := (span_bounds hd hd' hu hv).1
  have hf : 100000*(3*t) < d*span d u v := by
    linarith only [ht',mul_le_mul_of_nonneg_left hh hd.le,pow_pos hd 2]
  have hs : t ≤ 3*t := by linarith
  obtain ⟨_,_,hm,hv'⟩ := fix_estimate hσ hd hd' hu hv (by positivity) hf
    (hk'.trans hs) (hl'.trans hs) (hk.trans hs) hw' (by unfold w;abel) he
  obtain ⟨hx,hy⟩ := raw_sine hd hd' hu hv he
  have h₀ : |half k.2 w.2| ≤ |half k'.2 l'.2| + d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,add_sq,sq_abs]
    linarith only [(abs_le.mp hv').1,ht,ht',mul_nonneg (abs_nonneg (half k'.2 l'.2)) hd.le]
  have h₁ : 20000*t ≤ d := by nlinarith only [ht',hd,hd',ht]
  have h₂ := (abs_sub_abs_le_abs_sub (mid k.2 w.2) (mid k'.2 l'.2)).trans
    ((abs_sub_comm ..).trans_le hm)
  constructor
  · rw [show s k.2 = mid k.2 w.2 + half k.2 w.2 by unfold mid half;ring]
    exact (abs_add_le ..).trans (by linarith only [h₀,h₁,h₂,hx,hd',ht])
  have he' : |s w.2-s l.2| ≤ gap w l := le_trans
    (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_left (step_nonneg ..))
  rw [half,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₀
  linarith only [hh,abs_sub_le (s k.2) (s w.2) (s l.2),h₀,h₁,hy,he',hw,hg,ht,hd]

theorem extend_close (hσ : σ^2=1) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hu : Good d u) (hv : Good d v) (ht : 0 ≤ t) (ht' : 100000000*t ≤ d^2)
    (hk : Thin (3*t) k) (hl : Thin t l) {P : Site L}
    (hg : gap (k+l) P ≤ 32*t) (he : extend (rate d u v) (pattern σ d u v) P ≠ 0) :
    Close d u v k l := by
  have hh := (pattern_compatible hσ hd hd' hu hv).support (rate_pos hd u v).le P
  have hx : pattern σ d u v (best P).1 (best P).2 ≠ 0 :=
    (lt_of_lt_of_le (lt_of_le_of_ne hh.1 (Ne.symm he)) hh.2).ne'
  have hm : distanceTo P (best P) ≤ 36*t := by
    refine (best_le P (k,l)).trans ?_
    change height k + height l + gap P (k+l) ≤ _
    rw [gap_comm]
    change height k ≤ _ at hk
    change height l ≤ _ at hl
    linarith
  unfold distanceTo radius at hm
  have h₁ := height_nonneg (best P).1
  have h₂ := height_nonneg (best P).2
  have h₃ := gap_nonneg P ((best P).1+(best P).2)
  refine nearby hσ hd hd' hu hv (by positivity : 0 ≤ 80*t) (by linarith)
    (hk.trans (by linarith)) (hl.trans (by linarith)) ?_ ?_ ?_ hx
  · change height _ ≤ _
    linarith
  · change height _ ≤ _
    linarith
  linarith only [gap_tri (k+l) P ((best P).1+(best P).2),h₁,h₂,hg,hm,ht]

end Side
end Moat
