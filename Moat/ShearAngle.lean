module

public import Moat.ShearSum
public import Moat.Chord
public import Moat.SpanFit
public import Moat.SpanTips

/-! # Uniform centered angles and Taylor estimates for either parity of the box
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


def actual (i : ZMod L) := angle (i+Atlas.center L) - angle (Atlas.center L)

theorem actual_trig (i : ZMod L) : cos (actual i) = Chords.c i ∧ sin (actual i) = s i := by
  rw [actual,cos_sub,sin_sub]
  let j := Atlas.center L
  change Chords.c (i+j) * Chords.c j + s (i+j) * s j = _ ∧
    s (i+j) * Chords.c j - Chords.c (i+j) * s j = _
  simp only [j,(trig_sum i (Atlas.center L)).1,(trig_sum i (Atlas.center L)).2]
  constructor
  · linear_combination Chords.c i * cs (Atlas.center L)
  · linear_combination s i * cs (Atlas.center L)

theorem actual_close (i : ZMod L) : |actual i - node i| ≤ step L := by
  have hn := NeZero.pos L
  have hi : ((L:ℝ)-2) ≤ 2*(L/2:ℕ) := by
    rw [sub_le_iff_le_add];exact_mod_cast show L ≤ 2*(L/2)+2 by omega
  have hj : 2*((L/2:ℕ):ℝ) ≤ L := by exact_mod_cast show 2*(L/2) ≤ L by omega
  have hl : 0 < (L:ℝ) := by exact_mod_cast hn
  rw [actual,node,show angle (i+Atlas.center L) =
    step L * ((i+Atlas.center L).val:ℝ) by rw [angle,step];ring,sub_sub_sub_cancel_left,
    angle,Atlas.center,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),step,abs_le]
  constructor <;> field_simp <;> linarith

theorem actual_max (i : ZMod L) : |actual i| ≤ π := by
  have h₁ := ZMod.val_lt (i+Atlas.center L)
  have h₂ := NeZero.pos L
  have h₃ : 2*((i+Atlas.center L).val:ℝ) ≤ L+2*(L/2:ℕ) := by
    exact_mod_cast show 2*(i+Atlas.center L).val ≤ L+2*(L/2) by omega
  have h₄ : 2*((L/2:ℕ):ℝ) ≤ L := by exact_mod_cast show 2*(L/2) ≤ L by omega
  have hl : 0 < (L:ℝ) := by exact_mod_cast h₂
  rw [actual,angle,angle]
  conv => lhs;arg 1;rhs;arg 2;lhs;rw [Atlas.center,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  rw [abs_le]
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α:=ℝ) (i+Atlas.center L).val]

theorem recover (i : ZMod L) : |node i| ≤ 12*stepDist i 0 + step L := by
  have he : |actual i| ≤ 12*stepDist i 0 := by
    have hh := LZ.Mid.recover (step_nonneg i 0) (by norm_num : (0:ℝ) ≤ 1)
      (x:=actual i) (y:=0) (by rw [sub_zero];linarith [actual_max i,pi_pos])
    rw [one_mul,one_mul,one_mul,sub_zero,(actual_trig i).1,(actual_trig i).2] at hh
    rw [stepDist,show Chords.c (0 : ZMod L) = cos 0 by simp [Chords.c,angle],
      show s (0:ZMod L) = sin 0 by simp [s,angle]] at hh ⊢
    exact hh (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  linarith only [he,actual_close i,abs_sub_abs_le_abs_sub (node i) (actual i),
    abs_sub_comm (node i) (actual i)]

theorem add (i j : ZMod L) :
    |Chords.c (i+j) - Chords.c i + s i * node j| ≤ (node j)^2 + step L := by
  have ht := cos_taylor (angle i) (node j)
  have he := abs_cos_sub_cos_le (angle i + actual j) (angle i + node j)
  rw [add_sub_add_left_eq_sub] at he
  have hm : cos (angle i+actual j) = Chords.c (i+j) := by
    rw [cos_add,(actual_trig j).1,(actual_trig j).2,c_sum]
    rfl
  rw [hm] at he
  unfold Chords.c s at *
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (he.trans (actual_close j)),abs_le.mp ht]

theorem sub (i j : ZMod L) :
    |Chords.c (i-j) - Chords.c i - s i * node j| ≤ (node j)^2 + step L := by
  have ht := cos_taylor (angle i) (-node j)
  rw [neg_sq,mul_neg,←sub_eq_add_neg (angle i)] at ht
  have he := abs_cos_sub_cos_le (angle i - actual j) (angle i - node j)
  rw [sub_sub_sub_cancel_left,abs_sub_comm (node j)] at he
  have hm : cos (angle i-actual j) = Chords.c (i-j) := by
    rw [cos_sub,(actual_trig j).1,(actual_trig j).2,sub_eq_add_neg,c_sum,
      (SpanPair.invert j).1,(SpanPair.invert j).2,mul_neg,sub_neg_eq_add]
    rfl
  rw [hm] at he
  unfold Chords.c s at *
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (he.trans (actual_close j)),abs_le.mp ht]

end Shear
end Moat
