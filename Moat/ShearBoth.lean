module

public import Moat.ShearPoint

/-! # Summing both orientations and including the complement of the two small charts
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Shear
open Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L}
    {x y a b c d t e δ u v : ℝ}

open Moat.Chords
variable {k q l p z : Site L} {r h α β η : ℝ}

variable {B H T : ℝ}

open Moat.Trio


theorem level (_hδ : 0 < δ) (a b : ℝ) :
    (max δ (max a b))^2 ≤ δ^2 + a^2 + b^2 := by
  rcases le_total δ (max a b) with h | h
  · rw [max_eq_right h]
    rcases le_total a b with hh | hh
    · rw [max_eq_right hh]; linarith [sq_nonneg a,sq_nonneg δ]
    · rw [max_eq_left hh]; linarith [sq_nonneg b,sq_nonneg δ]
  rw [max_eq_left h]
  linarith [sq_nonneg a,sq_nonneg b]

theorem cover
    (hδ : 0 < δ) (hT : δ ≤ T) (he : 0 ≤ e) (he' : e ≤ 1)
    (hs : step L ≤ e*δ) (hB : B^2*T ≤ e)
    (hk : height k ≤ e*δ) (hl : height l ≤ e*δ)
    (hu : |s k.2| * B ≤ e) (hv : |Chords.c k.1| * B ≤ e)
    (hr : 0 < |s l.2|) (hr' : 10^8*T ≤ |s l.2|^2)
    (hb : 10^8 ≤ B * |s l.2|) (ha : |s k.2| ≤ |s l.2|/4) (q : Site L) :
    Trio.inverse δ (k+l) q ≤
      (1+126*e) * (model δ (s l.1) (s l.2) (q-k) +
        model δ (s l.1) (s l.2) (k+l-q-k)) + 1/T^2 := by
  let h := max δ (max (height q) (height (k+l-q)))
  have hh : δ ≤ h := le_max_left ..
  have hp := hδ.trans_le hh
  have hq : height q ≤ h := (le_max_left ..).trans (le_max_right ..)
  have hq' : height (k+l-q) ≤ h := (le_max_right ..).trans (le_max_right ..)
  have hc : h^2 ≤ δ^2 + height q^2 + height (k+l-q)^2 := level hδ _ _
  by_cases hm : h ≤ T
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hd := (mul_le_of_le_one_left hδ.le he').trans hh
    have hg := SpanPair.fit hp.le (by linarith only [hm,hr'] : 10^8*h ≤ |s l.2|^2)
      (hk.trans hd) (hl.trans hd) hr ha rfl hq hq' (by abel)
    have hpoint (v : Site L) (hg : gap k v ≤ 1000000*h/|s l.2|)
        (ha : height v ≤ h) (hb' : height (k+l-v) ≤ h)
        (hc' : h^2 ≤ δ^2+height v^2+height (k+l-v)^2) :
        Trio.inverse δ (k+l) v ≤ (1+126*e) * model δ (s l.1) (s l.2) (v-k) := by
      have hb₁ := box (z:=v-k) (k:=k) hp.le (hs.trans hd) hr (s_range _) hb
        (by rwa [show k+(v-k)=v by abel])
      have hx := mul_le_mul_of_nonneg_left hh he
      simpa only [show k+(v-k)=v by abel,show l-(v-k)=k+l-v by abel] using
        point (k:=k) (l:=l) hδ hh he he'
          ((mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans hB)
          (hs.trans hx) (hk.trans hx) (hl.trans hx) hu hv hb₁
          (by rwa [show k+(v-k)=v by abel]) (by rwa [show l-(v-k)=k+l-v by abel])
          (by rwa [show k+(v-k)=v by abel,show l-(v-k)=k+l-v by abel])
    rcases hg with h₁|h₂
    · exact (hpoint q (by linarith only [h₁,gap_nonneg l (k+l-q)]) hq hq' hc).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (model_nonneg ..)) (by positivity))
    have hv' := hpoint (k+l-q) (by linarith only [h₂,gap_nonneg l q]) hq' (by rwa [sub_sub_cancel])
      (by rw [sub_sub_cancel];linarith only [hc])
    rw [show Trio.inverse δ (k+l) q = Trio.inverse δ (k+l) (k+l-q) by
      rw [Trio.inverse,Trio.inverse,sub_sub_cancel,add_right_comm]]
    exact hv'.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (model_nonneg ..)) (by positivity))
  apply le_add_of_nonneg_of_le
    (mul_nonneg (by positivity) (add_nonneg (model_nonneg ..) (model_nonneg ..)))
  rw [Trio.inverse,←one_div]
  exact one_div_le_one_div_of_le (sq_pos_of_pos (hδ.trans_le hT))
    ((pow_le_pow_left₀ (hδ.le.trans hT) (le_of_not_ge hm) 2).trans hc)

end Shear
end Moat
