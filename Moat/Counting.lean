module

public import Moat.Band
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A uniform finite-grid bound on the cardinality of the moat tube
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


variable {L : ℕ} [NeZero L]

theorem angle_bounds (x : ZMod L) : 0 ≤ angle x ∧ angle x ≤ 2 * π := by
  have hp := pi_pos
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  unfold angle
  refine ⟨by positivity,mul_le_of_le_one_right (by positivity) ?_⟩
  exact (div_le_one hL).mpr (by exact_mod_cast (ZMod.val_lt x).le)

theorem abs_sin_lower {a : ℝ} (hc : |cos a| ≤ 3/4) : 1/2 ≤ |sin a| := by
  have hc' := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at hc'
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  linarith [sin_sq_add_cos_sq a]

theorem cos_width {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 2 * π) (hb : 0 ≤ b ∧ b ≤ 2 * π)
    (h : a ≤ π ↔ b ≤ π) (hca : |cos a| ≤ 3/4) (hcb : |cos b| ≤ 3/4) :
    |a-b| ≤ π * |cos a - cos b| := by
  have hsa := abs_sin_lower hca
  have hsb := abs_sin_lower hcb
  have sign (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 2 * π) (hl : ¬ x ≤ π) : sin x ≤ 0 := by
    rw [← sin_sub_two_pi]
    exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hx.2]) (by linarith)
  have h₁ : 1 ≤ |sin a + sin b| ∧ |(a-b)/2| ≤ π / 2 := by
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
  have hsin : 1 ≤ |2 * sin ((a+b)/2)| := by
    rw [sin_add_sin,abs_mul] at h₁
    exact h₁.1.trans (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
  have h₂ := mul_abs_le_abs_sin h₁.2
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h₂
  rw [cos_sub_cos,abs_mul,neg_mul,abs_neg]
  calc
    |a-b| = π * (2 / π * (|a-b| / 2)) := by field_simp
    _ ≤ π * |sin ((a-b)/2)| := mul_le_mul_of_nonneg_left h₂ pi_pos.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) hsin) pi_pos.le

theorem angle_separation (x y : ZMod L) (h : angle x ≤ π ↔ angle y ≤ π)
    (hx : |cos (angle x)| ≤ 3/4) (hy : |cos (angle y)| ≤ 3/4)
    {s c : ℝ} (hx' : |cos (angle x) - c| ≤ s) (hy' : |cos (angle y) - c| ≤ s) :
    (x.val : ℝ) - y.val ≤ s * L := by
  have h₁ := (le_abs_self _).trans (cos_width (angle_bounds x) (angle_bounds y) h hx hy)
  have h₂ : |cos (angle x) - cos (angle y)| ≤ 2 * s := by
    rw [abs_le] at hx' hy' ⊢
    constructor <;> linarith
  have hp := h₁.trans (mul_le_mul_of_nonneg_left h₂ pi_pos.le)
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  unfold angle at hp
  field_simp at hp
  linarith

theorem val_card_bound (S : Finset (ZMod L)) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x ∈ S, ∀ y ∈ S, (x.val : ℝ) - y.val ≤ a) :
    (S.card : ℝ) ≤ a + 1 := by
  let T := S.image ZMod.val
  have ht : T.card = S.card := card_image_of_injective S (ZMod.val_injective L)
  rcases T.eq_empty_or_nonempty with he|hne
  · rw [← ht, he,card_empty,Nat.cast_zero]; linarith
  let i := T.min' hne
  let j := T.max' hne
  have hi : i ∈ T := min'_mem _ _
  have hj : j ∈ T := max'_mem _ _
  have hb : i ≤ j := le_max' _ _ hi
  have ht' : T ⊆ Icc i j := fun x hx => mem_Icc.mpr ⟨min'_le _ _ hx, le_max' _ _ hx⟩
  have h₁ := card_le_card ht'
  rw [Nat.card_Icc] at h₁
  have h₂ : (T.card : ℝ) + i ≤ (j : ℝ) + 1 := by
    exact_mod_cast (by omega : T.card + i ≤ j + 1)
  obtain ⟨x,hx,hxi⟩ := mem_image.mp hi
  obtain ⟨y,hy,hyj⟩ := mem_image.mp hj
  have h₃ := h y hy x hx
  rw [hxi,hyj] at h₃
  rw [← ht]
  linarith

def strip (L : ℕ) [NeZero L] (c s : ℝ) :=
  univ.filter (fun x : ZMod L => |cos (angle x)| ≤ 3/4 ∧ |cos (angle x) - c| ≤ s)

theorem strip_card (c s : ℝ) (hs : 0 ≤ s) :
    ((strip L c s).card : ℝ) ≤ 2 * (s * L + 1) := by
  let P := fun x : ZMod L => angle x ≤ π
  let S := strip L c s
  have h (A : Finset (ZMod L)) (hA : A ⊆ S)
      (he : ∀ x ∈ A, ∀ y ∈ A, P x ↔ P y) :
      (A.card : ℝ) ≤ s * L + 1 := by
    apply val_card_bound A (by positivity)
    intro x hx y hy
    have hx' := (mem_filter.mp (hA hx)).2
    have hy' := (mem_filter.mp (hA hy)).2
    exact angle_separation x y (he x hx y hy) hx'.1 hy'.1 hx'.2 hy'.2
  have hl := h (S.filter P) (filter_subset _ _) (fun _ hx _ hy =>
    iff_of_true (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  have hr := h (S.filter fun x => ¬ P x) (filter_subset _ _) (fun _ hx _ hy =>
    iff_of_false (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  change (S.card : ℝ) ≤ _
  rw [← card_filter_add_card_filter_not P,Nat.cast_add]
  linarith

def rows (L : ℕ) [NeZero L] (s : ℝ) : Finset (Site L) :=
  univ.biUnion fun y : ZMod L => (strip L (1 - cos (angle y)) s).image (fun x => (x,y))

theorem rows_card (s : ℝ) (hs : 0 ≤ s) :
    ((rows L s).card : ℝ) ≤ L * (2 * (s * L + 1)) := by
  unfold rows
  calc
    _ ≤ ((∑ y : ZMod L, ((strip L (1 - cos (angle y)) s).image (fun x => (x,y))).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _ : ZMod L, 2 * (s * L + 1) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun _ _ => (Nat.cast_le.mpr card_image_le).trans (strip_card _ _ hs)
    _ = _ := by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]

theorem rows_mem {s : ℝ} (x y : ZMod L)
    (hx : |cos (angle x)| ≤ 3/4) (hs : |cos (angle x) + cos (angle y) - 1| ≤ s) :
    (x,y) ∈ rows L s := by
  refine mem_biUnion.mpr ⟨y, mem_univ _, mem_image.mpr ⟨x, ?_, rfl⟩⟩
  refine mem_filter.mpr ⟨mem_univ _,hx,?_⟩
  rwa [show cos (angle x) - (1 - cos (angle y)) =
      cos (angle x) + cos (angle y) - 1 by ring]

theorem shell_cover {s : ℝ} (hs : s ≤ 1/4) :
    shell L s ⊆ rows L s ∪ (rows L s).image Prod.swap := by
  rintro ⟨x,y⟩ h
  have he := (mem_shell (L := L) (s := s) (k := (x,y))).mp h
  simp only [momentum, g] at he
  by_cases hx : |cos (angle x)| ≤ 3/4
  · exact mem_union_left _ (rows_mem x y hx he)
  · refine mem_union_right _ (mem_image.mpr ⟨(y,x),rows_mem y x ?_ ?_,rfl⟩)
    · rw [abs_le] at he hx ⊢
      have hx' : -(3/4) ≤ cos (angle x) := by linarith [cos_le_one (angle y)]
      have hxx : 3/4 < cos (angle x) := lt_of_not_ge fun hb => hx ⟨hx',hb⟩
      constructor <;> linarith [cos_le_one (angle x)]
    · rwa [add_comm]

/-- No continuum approximation. This includes simultaneous grid and width changes. -/
theorem shell_card {s : ℝ} (hs : 0 ≤ s) (hL : 1 ≤ s * L) :
    ((shell L s).card : ℝ) ≤ 8 * s * volume L := by
  by_cases h : s ≤ 1/4
  · have hb : (shell L s).card ≤ (rows L s).card + (rows L s).card :=
      (card_le_card (shell_cover h)).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_image_le _))
    have hc := Nat.cast_le (α := ℝ) |>.mpr hb
    rw [Nat.cast_add] at hc
    unfold volume
    linarith only [hc,rows_card (L := L) s hs,
      mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) L)]
  · have he : (shell L s).card ≤ L^2 := by rw [← card_site]; exact card_le_univ _
    refine (Nat.cast_le (α := ℝ) |>.mpr he).trans ?_
    rw [Nat.cast_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith : (1 : ℝ) ≤ 8*s)

end Moat
