module

public import Moat.Tube

/-! # Uniform separation of the eight interior graph charts
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Tube
open Moat.Contour
variable {B : ℕ} [NeZero B] {i j : ZMod B}
    {e : Arc} {z u v x y t β δ K r a b w M : ℝ}

def margin (β : ℝ) := β^4/16

def tag (x y : ℝ) : Arc := (decide (cos y < cos x),decide (x < 0),decide (y < 0))

theorem margin_pos (hβ : 0 < β) : 0 < margin β := by unfold margin;positivity

theorem margin_le (hβ : 0 < β) (hβ' : β ≤ 1/3) : margin β ≤ 1/16 := by
  unfold margin
  exact div_le_div_of_nonneg_right (pow_le_one₀ hβ.le (by linarith)) (by norm_num)

theorem core_coord (hβ : 0 < β) (hz : z ∈ core β) :
    8*margin β ≤ coord z ∧ 16*margin β ≤ 1-2*coord z := by
  have ht := core_sub hβ hz
  have hx := pow_le_pow_left₀ hβ.le hz.1 4
  have hy := pow_le_of_le_one ht.1.le ht.2.le (by decide : (4:ℕ) ≠ 0)
  have hw := pow_le_of_le_one hβ.le (show β ≤ 1 from hz.1.trans ht.2.le) (by decide : (4:ℕ) ≠ 0)
  unfold margin coord
  constructor <;> linarith only [hx,hy,hw,hz.2]

theorem core_bounds (e : Arc) (hβ : 0 < β) (hz : z ∈ core β) :
    (8*margin β ≤ cos (arc e z).1 ∧ cos (arc e z).1 ≤ 1-8*margin β) ∧
    (8*margin β ≤ cos (arc e z).2 ∧ cos (arc e z).2 ≤ 1-8*margin β) ∧
    16*margin β ≤ |cos (arc e z).2 - cos (arc e z).1| := by
  rw [first_cos e (core_sub hβ hz),second_cos e (core_sub hβ hz)]
  obtain ⟨h₁,h₂⟩ := core_coord hβ hz
  have h₃ := margin_pos hβ
  split
  · refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,le_trans ?_ (neg_le_abs _)⟩
    linarith
  · refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,le_trans ?_ (le_abs_self _)⟩
    linarith

theorem trig_margin (hd : 0 < δ) (hx : |x| ≤ π) (hc : 8*δ ≤ cos x ∧ cos x ≤ 1-8*δ) :
    |x| ≤ π-1 ∧ 8*δ ≤ |x| ∧ 8*δ ≤ |sin x| := by
  have h₁ := abs_cos_sub_cos_le |x| π
  rw [cos_abs,cos_pi,abs_of_nonpos (sub_nonpos.mpr hx)] at h₁
  have h₂ := abs_cos_sub_cos_le x 0
  rw [cos_zero,sub_zero] at h₂
  refine ⟨by linarith [le_abs_self (cos x - -1)],
    by linarith [neg_le_abs (cos x - 1)],?_⟩
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  nlinarith [sin_sq_add_cos_sq x]

theorem both (e : Arc) (hβ : 0 < β) (hz : z ∈ core β) :
    (|(arc e z).1| ≤ π-1 ∧ 8*margin β ≤ |(arc e z).1| ∧ 8*margin β ≤ |sin (arc e z).1|) ∧
    (|(arc e z).2| ≤ π-1 ∧ 8*margin β ≤ |(arc e z).2| ∧ 8*margin β ≤ J (arc e z)) := by
  have hp := arc_mem e (Set.Ioo_subset_Icc_self (core_sub hβ hz))
  have he := core_bounds e hβ hz
  exact ⟨trig_margin (margin_pos hβ) hp.1 he.1,trig_margin (margin_pos hβ) hp.2.1 he.2.1⟩

theorem preserve {x y : ℝ} (h : |y-x| < |x|) : y < 0 ↔ x < 0 := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at h
    have := (abs_lt.mp h).1
    constructor <;> intro <;> linarith
  · rw [abs_of_nonpos hx] at h
    have hn := (abs_nonneg _).trans_lt h
    have := (abs_lt.mp h).2
    constructor <;> intro <;> linarith

theorem tag_eq (e : Arc) (hβ : 0 < β) (hz : z ∈ core β)
    (hx : |x-(arc e z).1| ≤ margin β) (hy : |y-(arc e z).2| ≤ margin β) :
    tag x y = e := by
  have hd := margin_pos hβ
  have he := both e hβ hz
  have hj := (core_bounds e hβ hz).2.2
  have hc : |(cos y-cos x) - (cos (arc e z).2-cos (arc e z).1)| <
      |cos (arc e z).2-cos (arc e z).1| := by
    have h₁ := abs_le.mp ((abs_cos_sub_cos_le ..).trans hx)
    have h₂ := abs_le.mp ((abs_cos_sub_cos_le ..).trans hy)
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hp := preserve hc
  simp only [sub_neg] at hp
  obtain ⟨_,h₁,h₂,h₃⟩ := label e (core_sub hβ hz)
  refine Prod.ext (Bool.eq_iff_iff.mpr ?_) (Prod.ext (Bool.eq_iff_iff.mpr ?_)
    (Bool.eq_iff_iff.mpr ?_))
  · simpa only [tag,decide_eq_true_eq] using hp.trans h₁.symm
  · have ht := preserve (hx.trans_lt (by linarith [he.1.2.1]))
    simpa only [tag,decide_eq_true_eq] using ht.trans h₂.symm
  · have ht := preserve (hy.trans_lt (by linarith [he.2.2.1]))
    simpa only [tag,decide_eq_true_eq] using ht.trans h₃.symm

end Tube
end Moat
