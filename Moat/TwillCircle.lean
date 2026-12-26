module

public import Moat.TwillKey

/-! # One-dimensional summability on the finite torus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Twill

open Moat.Chords Moat.Side
variable {L : ℕ} [NeZero L] {x y z k p q : Site L} {a b t d u r : ℝ}

def band (L : ℕ) [NeZero L] (u : ℝ) := univ.filter fun x : ZMod L => ‖1-ZMod.stdAddChar x‖ ≤ u

theorem band_card (hu : 0 < u) (hl : 1 ≤ u*L) :
    ((band L u).card:ℝ) ≤ 6*u*L := by
  rcases le_total u (1/2) with hu'|hu'
  · refine (Nat.cast_le.mpr (card_le_card ?_)).trans (arc_card 0 hu hl)
    intro x hx
    have hr : (ZMod.stdAddChar x).re = c x := by
      rw [ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp,Circle.coe_exp]
      exact Complex.exp_ofReal_mul_I_re _
    have hi : (ZMod.stdAddChar x).im = s x := by
      rw [ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp,Circle.coe_exp]
      exact Complex.exp_ofReal_mul_I_im _
    have h := (mem_filter.mp hx).2
    have he := (Complex.re_le_norm _).trans h
    have hf := (Complex.abs_im_le_norm _).trans h
    rw [Complex.sub_re,Complex.one_re,hr] at he
    rw [Complex.sub_im,Complex.one_im,hi,zero_sub,abs_neg] at hf
    exact mem_filter.mpr ⟨mem_univ _,by linarith,by simpa only [sub_zero] using hf⟩
  refine (Nat.cast_le.mpr (card_le_univ _)).trans ?_
  rw [ZMod.card]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)

theorem layers (hd : 0 < d) (hl : 1 ≤ d*L) (j : ℕ) :
    (∑ x ∈ band L (2^j*d), cost d x) ≤ 102*d*L-96*d^2*L/(2^j*d) := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    refine (sum_le_sum fun x _ => cost_one hd x).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact (band_card hd hl).trans_eq (by field_simp;ring)
  | succ j ih =>
    let v := (2:ℝ)^j*d
    have he : d ≤ v := le_mul_of_one_le_left hd.le (one_le_pow₀ (by norm_num))
    have hp := hd.trans_le he
    rw [pow_succ',mul_assoc]
    have hs : band L v ⊆ band L (2*v) := fun x hx =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans (by linarith)⟩
    rw [←sum_sdiff hs]
    have hw (x : ZMod L) (hx : x ∈ band L (2*v) \ band L v) :
        cost d x ≤ (2*d/v)^2 :=
      cost_decay hd hp (le_of_not_ge fun h => (mem_sdiff.mp hx).2
        (mem_filter.mpr ⟨mem_univ _,h⟩))
    refine (add_le_add (sum_le_sum hw) ih).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hc := (Nat.cast_le (α:=ℝ)).mpr (card_le_card (sdiff_subset
      (s:=band L (2*v)) (t:=band L v))) |>.trans
      (band_card (by positivity) (by
        linarith only [hl,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg L)]))
    refine (add_le_add (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) le_rfl).trans_eq ?_
    unfold v
    field_simp
    ring

theorem circle (hd : 0 < d) (hl : 1 ≤ d*L) :
    ∑ x : ZMod L, cost d x ≤ 102*d*L := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (2/d) (by norm_num : (1:ℝ)<2)
  rw [div_lt_iff₀ hd] at hj
  have he : band L (2^j*d) = univ := by
    apply eq_univ_of_forall
    intro x
    refine mem_filter.mpr ⟨mem_univ _,(norm_sub_le ..).trans ?_⟩
    rw [norm_one,unit]
    linarith
  rw [←he]
  exact (layers hd hl j).trans (sub_le_self _ (by positivity))

end Twill
end Moat
