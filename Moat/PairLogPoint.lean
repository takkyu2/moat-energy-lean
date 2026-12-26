module

public import Moat.PairLogOuter

/-! # First-order chart error measured at the actual radial scale
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace PairLog

open Moat.Atlas Moat.Chords Moat.Shear
variable {L : ℕ} [NeZero L] {k l q P : Site L}
  {r t w u a b e δ s₀ T B D A d α η : ℝ}
local notation "𝑉" => volume L


def depth (δ : ℝ) (P q : Site L) := max δ (max (height q) (height (P-q)))

omit [NeZero L] in
theorem le_depth (δ : ℝ) (P q : Site L) : δ ≤ depth δ P q := le_max_left ..

omit [NeZero L] in
theorem inv_bound (hδ : 0 < δ) (P q : Site L) :
    Trio.inverse δ P q ≤ 1/(depth δ P q)^2 := by
  rw [Trio.inverse,←one_div]
  exact one_div_le_one_div_of_le (sq_pos_of_pos (hδ.trans_le (le_depth ..))) (level hδ _ _)

theorem tangent
    (hδ : 0 < δ) (he : 0 ≤ e) (he' : e ≤ 1)
    (hs : step L ≤ e*δ) (hB : B^2*T ≤ e)
    (hk : height k ≤ e*δ) (hl : height l ≤ e*δ)
    (hu : |s k.2| * B ≤ e) (hv : |Chords.c k.1| * B ≤ e)
    (hr : 0 < |s l.2|) (hr' : 10^8*T ≤ |s l.2|^2)
    (hb : 10^8 ≤ B * |s l.2|) (ha : |s k.2| ≤ |s l.2|/4) (q : Site L)
    (hm : depth δ (k+l) q ≤ T) :
    Trio.inverse δ (k+l) q ≤
      (1+126*e) * (model δ (s l.1) (s l.2) (q-k) +
        model δ (s l.1) (s l.2) (k+l-q-k)) := by
  let h := max δ (max (height q) (height (k+l-q)))
  have hh : δ ≤ h := le_max_left ..
  have hp := hδ.trans_le hh
  have hq : height q ≤ h := (le_max_left ..).trans (le_max_right ..)
  have hq' : height (k+l-q) ≤ h := (le_max_right ..).trans (le_max_right ..)
  have hc : h^2 ≤ δ^2 + height q^2 + height (k+l-q)^2 := level hδ _ _
  change h ≤ T at hm
  have hd := (mul_le_of_le_one_left hδ.le he').trans hh
  have hg := SpanPair.fit hp.le (by linarith only [hm,hr'] : 10^8*h ≤ |s l.2|^2)
    (hk.trans hd) (hl.trans hd) hr ha rfl hq hq' (by abel)
  have hpoint (v : Site L) (hg : gap k v ≤ 1000000*h/|s l.2|)
      (ha : height v ≤ h) (hb' : height (k+l-v) ≤ h)
      (hc' : h^2 ≤ δ^2+height v^2+height (k+l-v)^2) :
      Trio.inverse δ (k+l) v ≤ (1+126*e) * model δ (s l.1) (s l.2) (v-k) := by
    have hb₁ := Shear.box (z:=v-k) (k:=k) hp.le (hs.trans hd) hr (s_range _) hb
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

theorem separate {x y h : ℝ} (hy : 0 ≤ y) (he : 0 ≤ e) (hh : 0 < h)
    (hx : x ≤ 1/h^2) (hm : x ≤ (1+126*max e (B^2*h))*y) :
    x ≤ (1+126*e)*y + (126*B^2)*(1/h) := by
  rcases le_total x y with hl|hl
  · exact hl.trans (le_add_of_le_of_nonneg (le_mul_of_one_le_left hy
      (by linarith)) (by positivity))
  refine hm.trans ?_
  have ha := max_le (le_add_of_nonneg_right (by positivity : 0 ≤ B^2*h))
    (le_add_of_nonneg_left he)
  have hb := mul_le_mul_of_nonneg_left (hl.trans hx) (show 0 ≤ B^2*h by positivity)
  rw [show B^2*h*(1/h^2) = B^2*(1/h) by field_simp] at hb
  linarith only [mul_le_mul_of_nonneg_right ha hy,hb]

end PairLog
end Moat
