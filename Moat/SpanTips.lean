module

public import Moat.SpanStable

/-! # Uniform finite cover when the competing chord has larger radial errors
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


omit [NeZero L] in
theorem by_axis (ha : |s k.2| ≤ a) (ht : t ≤ a) (hk : Thin t k) :
    |c k.2-1| ≤ 200*a ∧ |c k.1| ≤ 201*a ∧ 1-|s k.1| ≤ 201*a := by
  have hn := (abs_nonneg ..).trans ha
  have hy : |c k.2-1| ≤ 200*a := by
    rw [abs_of_nonpos (sub_nonpos.mpr (abs_le.mp (c_range _)).2)]
    by_cases he : t ≤ 1/100
    · linarith only [(cos_y he hk).2.1,ha,hn,show |s k.2|^2 ≤ |s k.2| by
        rw [sq];exact mul_le_of_le_one_right (abs_nonneg _) (s_range _)]
    linarith only [he,ht,(abs_le.mp (c_range k.2)).1]
  have hx : |c k.1| ≤ 201*a := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hk.equation,abs_le.mp hy,ht]
  have h (x : ℝ) (hx : |x| ≤ 1) : x^2 ≤ |x| := by
    rw [←sq_abs,sq];exact mul_le_of_le_one_right (abs_nonneg _) hx
  exact ⟨hy,hx,by linarith only [cs k.1,h _ (c_range k.1),h _ (s_range k.1),hx]⟩

theorem invert (x : ZMod L) : c (-x) = c x ∧ s (-x) = -s x := by
  have he := decode x (-x)
  rw [add_neg_cancel,show c (0 : ZMod L) = 1 by simp [c,angle],
    show s (0 : ZMod L) = 0 by simp [s,angle]] at he
  simpa using he

theorem axis_disks (h : |s k.2| ≤ a) (h' : |s l.2| ≤ a)
    (ht : t ≤ a) (hk : Thin t k) (hl : Thin t l) :
    gap l k ≤ 1500*a ∨ gap l (-k) ≤ 1500*a := by
  have hn := (abs_nonneg ..).trans h
  obtain ⟨hc,hx,hs⟩ := by_axis h ht hk
  obtain ⟨hc',hx',hs'⟩ := by_axis h' ht hl
  have he : abs (|s l.1|-|s k.1|) ≤ 201*a := by
    rw [abs_le];constructor <;> linarith only [hs,hs',s_range l.1,s_range k.1]
  have hm := (abs_sub ..).trans (add_le_add hx' hx)
  have hu := (abs_sub ..).trans (add_le_add hc' hc)
  rw [sub_sub_sub_cancel_right] at hu
  rcases split_sign (s l.1) (s k.1) with hh|hh
  · left
    unfold gap stepDist
    linarith only [hm,hu,hh,he,(abs_sub ..).trans (add_le_add h' h),hn]
  right
  unfold gap stepDist
  rw [Prod.fst_neg,Prod.snd_neg,(invert _).1,(invert _).2,(invert _).1,(invert _).2,
    sub_neg_eq_add,sub_neg_eq_add]
  linarith only [hm,hu,hh,he,(abs_add_le ..).trans (add_le_add h' h),hn]

end SpanPair
end Moat
