module

public import Moat.Mask

/-! # Square-root convergence of state counts at a vertical tangent
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Chords

variable {L : ℕ} [NeZero L]

variable {r t w : ℝ}

omit [NeZero L] in
theorem half_sin_sq (x : ℝ) : 2 * sin (x/2)^2 = 1 - cos x := by
  have h := cos_two_mul' (x/2)
  rw [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] at h
  linarith only [h,sin_sq_add_cos_sq (x/2)]

omit [NeZero L] in
theorem half_projection {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 2*π) (hy : 0 ≤ y ∧ y ≤ 2*π)
    (h : x ≤ π ↔ y ≤ π) :
    (2/π * |(x-y)/2|)^2 ≤ |cos x - cos y|/2 := by
  have sign (a : ℝ) (ha : a ≤ 2 * π) (hb : ¬a ≤ π) : sin a ≤ 0 := by
    rw [← sin_sub_two_pi]
    exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  have hsg : 0 ≤ sin x * sin y ∧ |(x-y)/2| ≤ π/2 := by
    by_cases he : x ≤ π
    · exact ⟨mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 he)
        (sin_nonneg_of_nonneg_of_le_pi hy.1 (h.mp he)),
        abs_le.mpr ⟨by linarith [hx.1,h.mp he],by linarith [hy.1]⟩⟩
    · have hf := mt h.mpr he
      exact ⟨mul_nonneg_of_nonpos_of_nonpos (sign x hx.2 he) (sign y hy.2 hf),
        abs_le.mpr ⟨by linarith [hy.2],by linarith [hx.2]⟩⟩
  have hm : |sin ((x-y)/2)| ≤ |sin ((x+y)/2)| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,sq_abs]
    have ha := half_sin_sq (x+y)
    have hb := half_sin_sq (x-y)
    rw [cos_add] at ha
    rw [cos_sub] at hb
    linarith only [ha,hb,hsg.1]
  refine (pow_le_pow_left₀ (by positivity) (mul_abs_le_abs_sin hsg.2) 2).trans ?_
  rw [cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right hm (abs_nonneg (sin ((x-y)/2)))]

theorem spread (x y : ZMod L) (h : angle x ≤ π ↔ angle y ≤ π)
    (hx : |c x - w| ≤ r) (hy : |c y - w| ≤ r) :
    (x.val:ℝ) - y.val ≤ √r * L := by
  have hh := half_projection (angle_bounds x) (angle_bounds y) h
  have he : |cos (angle x) - cos (angle y)|/2 ≤ r := by
    change |c x - c y|/2 ≤ r
    linarith only [hx,hy,abs_sub_le (c x) w (c y),abs_sub_comm (c y) w]
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hb := sqrt_le_sqrt (hh.trans he)
  rw [sqrt_sq_eq_abs,abs_of_nonneg (by positivity),abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
  have hu := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (le_abs_self (angle x-angle y)) (by norm_num : (0:ℝ) ≤ 2))
      (show 0 ≤ 2/π by positivity)
  have ht := hu.trans hb
  unfold angle at ht
  field_simp at ht
  linarith [sqrt_nonneg r,mul_nonneg (sqrt_nonneg r) hp.le]

def cover (L : ℕ) [NeZero L] (w r : ℝ) :=
  univ.filter (fun x : ZMod L => |c x - w| ≤ r)

theorem cover_size (w r : ℝ) :
    ((cover L w r).card:ℝ) ≤ 2 * (√r*L+1) := by
  let P := fun x : ZMod L => angle x ≤ π
  let S := cover L w r
  have h (A : Finset (ZMod L)) (hA : A ⊆ S)
      (he : ∀ x ∈ A, ∀ y ∈ A, P x ↔ P y) :
      (A.card : ℝ) ≤ √r * L + 1 := by
    apply val_card_bound A (by positivity)
    intro x hx y hy
    exact spread (w:=w) (r:=r) x y (he x hx y hy) (mem_filter.mp (hA hx)).2 (mem_filter.mp (hA hy)).2
  have hl := h (S.filter P) (filter_subset _ _) (fun _ hx _ hy =>
    iff_of_true (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  have hr := h (S.filter fun x => ¬ P x) (filter_subset _ _) (fun _ hx _ hy =>
    iff_of_false (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  change (S.card:ℝ) ≤ _
  rw [← card_filter_add_card_filter_not P,Nat.cast_add]
  linarith

def tube (L : ℕ) [NeZero L] (w r t : ℝ) := (cover L w (3*r)).biUnion fun y =>
  (strip L (1-c y) t).image (fun x => (x,y))

theorem tube_bound (w : ℝ) (ht : 0 < t) (hr : t ≤ r) (hr' : r ≤ 1)
    (hL : 1 ≤ t*L) :
    ((tube L w r t).card:ℝ) ≤ 24*√r*t*volume L := by
  have hp := ht.trans_le hr
  have hh : 1 ≤ √r*L :=
    hL.trans (mul_le_mul_of_nonneg_right (hr.trans (le_sqrt_of_sq_le (by nlinarith)))
      (Nat.cast_nonneg _))
  have he : √(3*r) ≤ 2*√r := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt hp.le]
    exact ⟨by positivity,by linarith⟩
  have hc : ((cover L w (3*r)).card:ℝ) ≤ 6*√r*L := by
    linarith only [cover_size (L := L) w (3*r),hh,
      mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) L)]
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

def patch (L : ℕ) [NeZero L] (w r t : ℝ) :=
  (shell L t).filter (fun k => |c k.1-w| ≤ 2*r)

theorem tube_mem {x y : ZMod L} (hx : |c x| ≤ 3/4) (hy : |c y - w| ≤ 3*r)
    (ht : |c x + c y - 1| ≤ t) : (x,y) ∈ tube L w r t := by
  unfold tube
  refine mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,
    mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx,?_⟩,rfl⟩⟩
  change |c x - (1-c y)| ≤ t
  rwa [show c x-(1-c y) = c x+c y-1 by ring]

theorem patch_cover (w : ℝ) (ht : t ≤ 1/4) (hr : t ≤ r) :
    patch L w r t ⊆ tube L (1-w) r t ∪ (tube L w r t).image Prod.swap := by
  rintro ⟨x,y⟩ hk
  obtain ⟨hk,hx⟩ := mem_filter.mp hk
  have hg := (mem_shell (k := (x,y)) (s := t)).mp hk
  change |c x+c y-1| ≤ t at hg
  change |c x-w| ≤ 2*r at hx
  have hh := abs_le.mp hg
  have hw := abs_le.mp hx
  by_cases h : |c x| ≤ 3/4
  · refine mem_union_left _ (tube_mem (x:=x) (y:=y) (w:=1-w) (r:=r) h ?_ hg)
    rw [abs_le];constructor <;> linarith only [hh,hw,hr]
  · refine mem_union_right _ (mem_image.mpr ⟨(y,x),tube_mem (x:=y) (y:=x) (t:=t) (w:=w) (r:=r) ?_ ?_ (by rwa [add_comm]),rfl⟩)
    · have hy := abs_le.mp (c_range y)
      have hx' := abs_le.mp (c_range x)
      rw [abs_le] at h ⊢
      have ht' : 3/4 < c x := lt_of_not_ge fun he => h ⟨by linarith only [hh,hy,ht],he⟩
      constructor <;> linarith only [ht',ht,hh,hx']
    · rw [abs_le];constructor <;> linarith only [hw]

theorem patch_size (w : ℝ) (ht : 0 < t) (ht' : t ≤ 1/4) (hr : t ≤ r) (hr' : r ≤ 1)
    (hL : 1 ≤ t*L) :
    ((patch L w r t).card:ℝ) ≤ 48*√r*t*volume L := by
  have hf := (card_le_card (patch_cover (L := L) w ht' hr)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hh := (Nat.cast_le (α:=ℝ)).mpr hf
  rw [Nat.cast_add] at hh
  linarith only [hh,tube_bound (1-w) ht hr hr' hL,tube_bound w ht hr hr' hL]

end Chords
end Moat
