module

public import Moat.Atlas

/-! # Real representatives for the periodic dispersion and a quadratic Taylor bound
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Atlas
variable {B : ℕ} [NeZero B] {i j : ZMod B} {x y a b c d t u v w : ℝ}

theorem node_mem (i : ZMod B) : node i ∈ Set.Ico (-π) π := by
  have h : ((i+center B).val : ℝ) < B := by exact_mod_cast ZMod.val_lt _
  have hp := step_pos B
  unfold node
  constructor
  · have : 0 ≤ step B * ((i+center B).val:ℝ) := by positivity
    linarith
  · linarith [mul_lt_mul_of_pos_left h hp,width B]

theorem center_angle (h : 2 ∣ B) : angle (center B) = π := by
  have hB := NeZero.pos B
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have he : (2:ℝ)*(B/2:ℕ) = B := by exact_mod_cast Nat.mul_div_cancel' h
  rw [angle,center,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  field_simp
  linarith

theorem trig (h : 2 ∣ B) (i : ZMod B) :
    cos (node i) = Chords.c i ∧ sin (node i) = Chords.s i := by
  have he : node i = angle (i+center B) - π := by rw [node,step,angle];ring
  have hc : Chords.c (center B) = -1 := by rw [Chords.c,center_angle h,cos_pi]
  have hs : Chords.s (center B) = 0 := by rw [Chords.s,center_angle h,sin_pi]
  rw [he,cos_sub_pi,sin_sub_pi]
  change -Chords.c (i+center B) = _ ∧ -Chords.s (i+center B) = _
  rw [(Chords.trig_sum _ _).1,(Chords.trig_sum _ _).2,hc,hs]
  simp

theorem add_trig (h : 2 ∣ B) (i j : ZMod B) :
    cos (node (i+j)) = cos (node i + node j) ∧
    sin (node (i+j)) = sin (node i + node j) := by
  rw [cos_add,sin_add,(trig h i).1,(trig h j).1,(trig h i).2,(trig h j).2,
    (trig h _).1,(trig h _).2]
  exact Chords.trig_sum .. |>.imp_right fun hh => hh.trans (by ring)

theorem node_band (h : 2 ∣ B) (p : Site B) :
    Duet.band p = cos (node p.1) + cos (node p.2) - 1 := by
  rw [(trig h _).1,(trig h _).1];rfl

theorem cos_taylor (x y : ℝ) : |cos (x+y) - cos x + sin x * y| ≤ y^2 := by
  have aux (a b : ℝ) (h : a < b) :
      ∃ c ∈ Set.Ioo a b, cos b - cos a = -sin c * (b-a) := by
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope cos (fun z => -sin z) h
      continuous_cos.continuousOn (fun z _ => hasDerivAt_cos z)
    exact ⟨c,hc,((eq_div_iff (sub_pos.mpr h).ne').mp he).symm⟩
  have main (c : ℝ) (hc : |x-c| ≤ |y|) (he : cos (x+y) - cos x = -sin c * y) :
      |cos (x+y) - cos x + sin x * y| ≤ y^2 := by
    rw [he,show -sin c * y + sin x * y = (sin x - sin c)*y by ring,abs_mul]
    exact (mul_le_mul_of_nonneg_right ((abs_sin_sub_sin_le ..).trans hc)
      (abs_nonneg _)).trans_eq (by rw [←sq,sq_abs])
  rcases lt_trichotomy y 0 with hy|hy|hy
  · obtain ⟨c,hc,he⟩ := aux (x+y) x (by linarith)
    exact main c (abs_le.mpr (by rw [abs_of_neg hy];constructor <;> linarith [hc.1,hc.2]))
      (by linarith)
  · simp [hy]
  · obtain ⟨c,hc,he⟩ := aux x (x+y) (by linarith)
    exact main c (abs_le.mpr (by rw [abs_of_pos hy];constructor <;> linarith [hc.1,hc.2]))
      (by linarith)

end Atlas
end Moat
