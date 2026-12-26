module

public import Moat.Crest

/-! # An angular localization width independent of the panel spacing
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Crest
open Moat.Chords Moat.Side Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v D : ℝ}

theorem nearby (hσ : σ^2=1) (hd : 0 < d) (hdD : d ≤ D) (hD' : D ≤ 1/1000)
    (hu : Good d u) (hv : Good d v) (ht : 0 ≤ t) (ht' : 1000000*t ≤ D^2)
    (hk : Thin t k) (hl : Thin t l) (hk' : Thin t k') (hl' : Thin t l')
    (hg : gap (k+l) (k'+l') ≤ t) (he : pattern σ d u v k' l' ≠ 0) :
    Close D u v k l := by
  have hd' := hdD.trans hD'
  have hD := hd.trans_le hdD
  let w := k'+l' + -k
  have hw : gap w l ≤ 2*gap (k+l) (k'+l') := by
    rw [gap_comm (k+l)]
    simpa only [add_right_comm k l (-k),add_neg_cancel,zero_add] using
      gap_shift (k'+l') (k+l) (-k)
  have hw' : Thin (3*t) w := by
    change height w ≤ _
    change height l ≤ t at hl
    linarith [change_g w l]
  have ht₀ : 3*t ≤ 1/100 := by nlinarith only [ht',hD,hD']
  have hs : t ≤ 3*t := by linarith
  obtain ⟨hi,hj,_⟩ := panel_mean hσ hd hd' hu hv (by linarith) hk' hl' he
  obtain ⟨hm,hv'⟩ := stable hσ hi hj (by positivity) (by linarith)
    (hk'.trans hs) (hl'.trans hs) (hk.trans hs) hw' (by unfold w;abel)
  obtain ⟨hx,hy⟩ := raw_sine hd hd' hu hv he
  have h₀ : |half k.2 w.2| ≤ |half k'.2 l'.2| + D := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,add_sq,sq_abs]
    linarith only [(abs_le.mp hv').1,ht,ht',mul_nonneg (abs_nonneg (half k'.2 l'.2)) hD.le]
  have h₁ : 200000*t ≤ D := by nlinarith only [ht',hD,hD',ht]
  have h₂ := (abs_sub_abs_le_abs_sub (mid k.2 w.2) (mid k'.2 l'.2)).trans
    ((abs_sub_comm ..).trans_le hm)
  constructor
  · rw [show s k.2 = mid k.2 w.2 + half k.2 w.2 by unfold mid half;ring]
    exact (abs_add_le ..).trans (by linarith only [h₀,h₁,h₂,hx,hD',ht])
  have he' : |s w.2-s l.2| ≤ gap w l := le_trans
    (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_left (step_nonneg ..))
  rw [half,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₀
  unfold span at hy ⊢
  linarith only [hdD,abs_nonneg (u-v),abs_sub_le (s k.2) (s w.2) (s l.2),h₀,h₁,hy,he',hw,hg,ht,hd]

theorem supported (hσ : σ^2=1) (hd : 0 < d) (hdD : d ≤ D) (hD' : D ≤ 1/1000)
    (hu : Good d u) (hv : Good d v) (ht : 0 ≤ t) (ht' : 100000000*t ≤ D^2)
    (hk : Thin (3*t) k) (hl : Thin t l) {P : Site L}
    (hg : gap (k+l) P ≤ 32*t) (he : extend (rate d u v) (pattern σ d u v) P ≠ 0) :
    Close D u v k l := by
  have hd' := hdD.trans hD'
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
  refine nearby hσ hd hdD hD' hu hv (by positivity : 0 ≤ 80*t) (by linarith)
    (hk.trans (by linarith)) (hl.trans (by linarith)) ?_ ?_ ?_ hx
  · change height _ ≤ _
    linarith
  · change height _ ≤ _
    linarith
  linarith only [gap_tri (k+l) P ((best P).1+(best P).2),h₁,h₂,hg,hm,ht]

end Crest
end Moat
