module

public import Moat.PatchCount
public import Moat.Mask

/-! # Linear angular width away from the ends of a cosine projection
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Chords

variable {L : ℕ} [NeZero L]

variable {δ d t w : ℝ}

omit [NeZero L] in
theorem scaled_separation {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 2*π) (hb : 0 ≤ b ∧ b ≤ 2*π)
    (h : a ≤ π ↔ b ≤ π) (hsa : √δ/2 ≤ |sin a|) (hsb : √δ/2 ≤ |sin b|) :
    √δ * |a-b| ≤ π * |cos a - cos b| := by
  have sign (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 2 * π) (hl : ¬ x ≤ π) : sin x ≤ 0 := by
    rw [← sin_sub_two_pi]
    exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hx.2]) (by linarith)
  have h₁ : √δ ≤ |sin a + sin b| ∧ |(a-b)/2| ≤ π / 2 := by
    by_cases hap : a ≤ π
    · have hbp := h.mp hap
      rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi ha.1 hap)] at hsa
      rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hb.1 hbp)] at hsb
      exact ⟨le_trans (by linarith) (le_abs_self _),
        abs_le.mpr ⟨by linarith [ha.1],by linarith [hb.1]⟩⟩
    · have hbp : ¬ b ≤ π := mt h.mpr hap
      rw [abs_of_nonpos (sign a ha hap)] at hsa
      rw [abs_of_nonpos (sign b hb hbp)] at hsb
      exact ⟨le_trans (by linarith) (neg_le_abs _),
        abs_le.mpr ⟨by linarith [hb.2],by linarith [ha.2]⟩⟩
  have hsin : √δ ≤ |2 * sin ((a+b)/2)| := by
    rw [sin_add_sin,abs_mul] at h₁
    exact h₁.1.trans (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
  have h₂ := mul_abs_le_abs_sin h₁.2
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h₂
  rw [cos_sub_cos,abs_mul,neg_mul,abs_neg]
  calc
    _ = π * (√δ * (2 / π * (|a-b| / 2))) := by field_simp
    _ ≤ π * (√δ * |sin ((a-b)/2)|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg _)) pi_pos.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsin (abs_nonneg _)) pi_pos.le

omit [NeZero L] in
theorem inner_sine (hδ : 0 < δ) (hw : δ ≤ w) (hw' : w ≤ 1-δ)
    (hd' : 6*d ≤ δ) {x : ZMod L} (hx : |c x-w| ≤ 3*d) :
    √δ/2 ≤ |s x| := by
  have he : δ/2 ≤ c x := by linarith [(abs_le.mp hx).1]
  have hf : c x ≤ 1-δ/2 := by linarith [(abs_le.mp hx).2]
  have hp : 0 ≤ c x := by linarith
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [div_pow,sq_sqrt hδ.le,sq_abs]
  linarith only [cs x,hf,hδ,mul_le_of_le_one_right hp (show c x ≤ 1 by linarith)]

theorem inner_diff (hδ : 0 < δ) (hw : δ ≤ w) (hw' : w ≤ 1-δ)
    (hd' : 6*d ≤ δ) (x y : ZMod L) (h : angle x ≤ π ↔ angle y ≤ π)
    (hx : |c x-w| ≤ 3*d) (hy : |c y-w| ≤ 3*d) :
    (x.val:ℝ) - y.val ≤ 3*(d/√δ)*L := by
  have he := (mul_le_mul_of_nonneg_left (le_abs_self (angle x-angle y)) (sqrt_nonneg δ)).trans
    (scaled_separation (angle_bounds x) (angle_bounds y) h (inner_sine hδ hw hw' hd' hx)
      (inner_sine hδ hw hw' hd' hy))
  have hg : |cos (angle x)-cos (angle y)| ≤ 6*d := by
    change |c x-c y| ≤ _
    rw [abs_le] at hx hy ⊢
    constructor <;> linarith only [hx,hy]
  have hh := he.trans (mul_le_mul_of_nonneg_left hg pi_pos.le)
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  unfold angle at hh
  field_simp at hh ⊢
  linarith

theorem inner_size (hδ : 0 < δ) (hw : δ ≤ w) (hw' : w ≤ 1-δ)
    (hd : 0 < d) (hd' : 6*d ≤ δ) (hl : 1 ≤ d*L) :
    ((cover L w (3*d)).card:ℝ) ≤ 8*(d/√δ)*L := by
  let P := fun x : ZMod L => angle x ≤ π
  let S := cover L w (3*d)
  have hs : 1 ≤ d/√δ*L := by
    apply hl.trans
    exact mul_le_mul_of_nonneg_right (le_div_iff₀ (by positivity) |>.mpr
      (mul_le_of_le_one_right hd.le (by rw [sqrt_le_iff];constructor <;> linarith)))
      (Nat.cast_nonneg L)
  have h (A : Finset (ZMod L)) (hA : A ⊆ S)
      (he : ∀ x ∈ A, ∀ y ∈ A, P x ↔ P y) :
      (A.card : ℝ) ≤ 3*(d/√δ)*L + 1 := by
    apply val_card_bound A (by positivity)
    intro x hx y hy
    exact inner_diff hδ hw hw' hd' x y (he x hx y hy) (mem_filter.mp (hA hx)).2
      (mem_filter.mp (hA hy)).2
  have ha := h (S.filter P) (filter_subset _ _) (fun _ hx _ hy =>
    iff_of_true (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  have hb := h (S.filter fun x => ¬ P x) (filter_subset _ _) (fun _ hx _ hy =>
    iff_of_false (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  change (S.card:ℝ) ≤ _
  rw [← card_filter_add_card_filter_not P,Nat.cast_add]
  linarith only [ha,hb,hs]

theorem inner_tube (hδ : 0 < δ) (hw : δ ≤ w) (hw' : w ≤ 1-δ)
    (hd' : 6*d ≤ δ) (ht : 0 < t) (htd : t ≤ d) (hL : 1 ≤ t*L) :
    ((tube L w d t).card:ℝ) ≤ 32*(d/√δ)*t*volume L := by
  have hc := inner_size hδ hw hw' (ht.trans_le htd) hd'
    (hL.trans (mul_le_mul_of_nonneg_right htd (Nat.cast_nonneg L)))
  unfold tube
  refine (Nat.cast_le.mpr (card_biUnion_le) : (_:ℝ) ≤ _).trans ?_
  rw [Nat.cast_sum]
  have hf (y : ZMod L) :
      (((strip L (1-c y) t).image (fun x => (x,y))).card:ℝ) ≤ 4*t*L := by
    refine (Nat.cast_le.mpr card_image_le).trans ((strip_card _ _ ht.le).trans ?_)
    linarith
  refine (sum_le_sum fun y _ => hf y).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by unfold volume;ring)

theorem inner_patch (hδ : 0 < δ) (hw : Center δ d w) (hd' : 6*d ≤ δ)
    (ht : 0 < t) (htd : t ≤ d) (hL : 1 ≤ t*L) :
    ((patch L w d t).card:ℝ) ≤ 64*(d/√δ)*t*volume L := by
  obtain ⟨hl,hr⟩ := hw
  have hf := (card_le_card (patch_cover (L := L) w (by linarith : t ≤ 1/4) htd)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hh := (Nat.cast_le (α:=ℝ)).mpr hf
  rw [Nat.cast_add] at hh
  have h₁ := inner_tube hδ (by linarith : δ ≤ w) (by linarith) hd' ht htd hL
  have h₂ := inner_tube hδ (by linarith : δ ≤ 1-w) (by linarith) hd' ht htd hL
  linarith only [hh,h₁,h₂]

end Chords
end Moat
