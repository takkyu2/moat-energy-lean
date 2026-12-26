module

public import Moat.CompassLinear

/-! # Rounding the Newton correction on any size of torus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Compass

open Moat.Chords Moat.Atlas Moat.Shear Moat.Slant
variable {L : ℕ} [NeZero L] {k l q z P : Site L} {o : Bool}
  {u v a b c₀ t x y R α η σ r D e : ℝ}

theorem rounded (L : ℕ) [NeZero L] (h : |x| ≤ R) (hR : R ≤ 1) (hg : 2*step L ≤ R) :
    ∃ (i : ZMod L) (y : ℝ), Turn i y ∧ |y| ≤ 2*R ∧ |y-x| ≤ 2*step L := by
  obtain ⟨i,hi⟩ := Atlas.cover L (x:=x) ⟨by linarith [abs_le.mp h,pi_gt_three],
    by linarith [abs_le.mp h,pi_gt_three]⟩
  have he : |actual i-x| ≤ 2*step L := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (actual_close i),abs_le.mp (drift hi)]
  exact ⟨i,actual i,actual_trig i,by linarith only [he,hg,h,abs_sub_abs_le_abs_sub (actual i) x],he⟩

theorem neg {i : ZMod L} (h : Turn i x) : Turn (-i) (-x) := by
  have h₀ : Turn (0:ZMod L) 0 := by simp [Turn,Chords.c,s,angle]
  simpa only [zero_sub] using h₀.sub h

theorem error {i : ZMod L} (hi : Turn i u) (hx : |u-x| ≤ 2*step L)
    (hu : |u| ≤ 2*R) (j : ZMod L) :
    |Chords.c (j+i) - Chords.c j + s j*x| ≤ (2*R)^2+2*step L := by
  have h := mul_le_of_le_one_left (abs_nonneg (u-x)) (s_range j)
  rw [←abs_mul] at h
  have hv := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [sq_abs] at hv
  rw [abs_le]
  constructor <;> linarith only [hv,abs_le.mp (hi.taylor j),abs_le.mp (h.trans hx)]

theorem reach (hx : |x| ≤ R) (hy : |y| ≤ R) (hR : R ≤ 1) (hg : 2*step L ≤ R)
    (hk : s k.1*x + s k.2*y = g (momentum k))
    (hl : s l.1*x + s l.2*y = -g (momentum l)) :
    ∃ z, gap (k+z) k ≤ 8*R ∧ gap (l-z) l ≤ 8*R ∧
      height (k+z) ≤ 8*R^2+4*step L ∧ height (l-z) ≤ 8*R^2+4*step L := by
  obtain ⟨i,u,hi,hu,hx'⟩ := rounded L hx hR hg
  obtain ⟨j,v,hj,hv,hy'⟩ := rounded L hy hR hg
  have hu' : |-u| ≤ 2*R := by rwa [abs_neg]
  have hv' : |-v| ≤ 2*R := by rwa [abs_neg]
  have hx'' : |-u - -x| ≤ 2*step L := by rwa [neg_sub_neg,abs_sub_comm]
  have hy'' : |-v - -y| ≤ 2*step L := by rwa [neg_sub_neg,abs_sub_comm]
  simp only [show ∀ a : Site L, g (momentum a) = Chords.c a.1 + Chords.c a.2 - 1 from
    fun _ => rfl] at hk hl
  refine ⟨(i,j),(Slant.moved (z:=(i,j)) hi hj k).trans (by linarith only [hu,hv]),?_,?_,?_⟩
  · rw [sub_eq_add_neg]
    have ha := Slant.moved (z:=(-i,-j)) (neg hi) (neg hj) l
    exact ha.trans (by linarith only [hu',hv'])
  · change |Chords.c (k.1+i)+Chords.c (k.2+j)-1| ≤ _
    rw [abs_le]
    constructor <;> linarith only [hk,abs_le.mp (error hi hx' hu k.1),abs_le.mp (error hj hy' hv k.2)]
  change |Chords.c (l.1-i)+Chords.c (l.2-j)-1| ≤ _
  rw [sub_eq_add_neg l.1,sub_eq_add_neg l.2,abs_le]
  constructor <;> linarith only [hl,abs_le.mp (error (neg hi) hx'' hu' l.1),
    abs_le.mp (error (neg hj) hy'' hv' l.2)]

end Compass
end Moat
