module

public import Moat.ChordData

/-! # Linear counting along a sine chart including either side of the endpoint
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Side
open Moat.Chords
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v : ℝ}


variable {r : ℝ}

omit [NeZero L] in
theorem sin_width {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 2 * π) (hb : 0 ≤ b ∧ b ≤ 2 * π)
    (h : a ≤ π ↔ b ≤ π) (hca : 1/4 ≤ cos a) (hcb : 1/4 ≤ cos b) :
    |a-b| ≤ 2 * π * |sin a - sin b| := by
  have h₁ : 1/2 ≤ |cos a + cos b| := by linarith [le_abs_self (cos a + cos b)]
  have hd : |(a-b)/2| ≤ π / 2 := by
    rw [abs_le]
    rcases le_or_gt a π with hh|hh
    · constructor <;> linarith [h.mp hh,ha.1,hb.1]
    have hh' := mt h.mpr (not_le.mpr hh)
    constructor <;> linarith [ha.2,hb.2]
  have hh : 1/2 ≤ |2 * cos ((a+b)/2)| := by
    rw [cos_add_cos,abs_mul] at h₁
    exact h₁.trans (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
  have h₂ := mul_abs_le_abs_sin hd
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h₂
  rw [sin_sub_sin,abs_mul]
  calc
    |a-b| = 2 * π * (1/2 * (2 / π * (|a-b| / 2))) := by field_simp
    _ ≤ 2 * π * (1/2 * |sin ((a-b)/2)|) := by gcongr
    _ ≤ 2 * π * (|2 * cos ((a+b)/2)| * |sin ((a-b)/2)|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (abs_nonneg _)) (by positivity)
    _ = _ := by simp only [abs_mul];ring

theorem sin_separation (x y : ZMod L) (h : angle x ≤ π ↔ angle y ≤ π)
    (hx : 1/4 ≤ c x) (hy : 1/4 ≤ c y)
    (hx' : |s x - u| ≤ r) (hy' : |s y - u| ≤ r) :
    (x.val : ℝ) - y.val ≤ 2 * r * L := by
  have h₁ := (le_abs_self _).trans (sin_width (angle_bounds x) (angle_bounds y) h hx hy)
  have h₂ : |sin (angle x) - sin (angle y)| ≤ 2 * r := by
    change |s x - s y| ≤ _
    rw [abs_le] at hx' hy' ⊢
    constructor <;> linarith
  have hp := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  unfold angle at hp
  field_simp at hp
  linarith

def arc (L : ℕ) [NeZero L] (u r : ℝ) : Finset (ZMod L) :=
  univ.filter fun y => 1/4 ≤ c y ∧ |s y - u| ≤ r

theorem arc_card (u : ℝ) (hr : 0 < r) (hL : 1 ≤ r*L) :
    ((arc L u r).card : ℝ) ≤ 6*r*L := by
  let P := fun x : ZMod L => angle x ≤ π
  let S := arc L u r
  have h (A : Finset (ZMod L)) (hA : A ⊆ S)
      (he : ∀ x ∈ A, ∀ y ∈ A, P x ↔ P y) :
      (A.card : ℝ) ≤ 2*r*L+1 := by
    apply val_card_bound A (by positivity)
    intro x hx y hy
    have hx' := (mem_filter.mp (hA hx)).2
    have hy' := (mem_filter.mp (hA hy)).2
    exact sin_separation x y (he x hx y hy) hx'.1 hy'.1 hx'.2 hy'.2
  have hl := h (S.filter P) (filter_subset _ _) (fun _ hx _ hy =>
    iff_of_true (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  have hr := h (S.filter fun x => ¬ P x) (filter_subset _ _) (fun _ hx _ hy =>
    iff_of_false (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  change (S.card : ℝ) ≤ _
  rw [← card_filter_add_card_filter_not P,Nat.cast_add]
  linarith

def cell (L : ℕ) [NeZero L] (u r t : ℝ) :=
  (shell L t).filter fun k => |s k.2| ≤ 19/20 ∧ |s k.2 - u| ≤ r

theorem cell_card (u : ℝ) (ht : 0 < t) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L)
    (hr : t ≤ r) :
    ((cell L u r t).card : ℝ) ≤ 24*r*t*volume L := by
  let A (y : ZMod L) := (strip L (1-c y) t).image (fun x => (x,y))
  have he : cell L u r t ⊆ (arc L u r).biUnion A := by
    intro k hk
    obtain ⟨hs,hx,hy⟩ := mem_filter.mp hk
    have hh := abs_le.mp (Thin.equation (mem_shell.mp hs))
    have h₀ : -(1/100) ≤ c k.2 := by linarith [(abs_le.mp (c_range k.1)).2]
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at h₁
    have hc : 3/10 ≤ c k.2 := by
      by_contra! hn
      nlinarith only [cs k.2,h₁,mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr hn.le)]
    refine mem_biUnion.mpr ⟨k.2,mem_filter.mpr ⟨mem_univ _,by linarith,hy⟩,
      mem_image.mpr ⟨k.1,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,rfl⟩⟩
    · change |c k.1| ≤ _
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (c_range k.2)).2]
    change |c k.1-(1-c k.2)| ≤ _
    rw [abs_le];constructor <;> linarith
  refine (Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  have hf (y : ZMod L) : ((A y).card:ℝ) ≤ 4*t*L :=
    (Nat.cast_le.mpr card_image_le).trans ((strip_card _ _ ht.le).trans (by linarith))
  refine (sum_le_sum fun y _ => hf y).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc := arc_card u (ht.trans_le hr)
    (hL.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg L)))
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by unfold volume;ring)

end Side
end Moat
