module

public import Moat.PairTaylor

/-! # Sandwich of the true sublevel between pairs of disjoint linearized ellipses
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

namespace Mid

local notation "𝕍" => MeasureTheory.volume

def radErr (q : Momentum) (s : ℝ) := 4 * (10000*s/J q)^2

def ellipses (q : Momentum) (r : ℝ) :=
  ellipse q (center q false) r ∪ ellipse q (center q true) r

variable {q k : Momentum} {s r : ℝ}

theorem err_nonneg (q : Momentum) (s : ℝ) : 0 ≤ radErr q s := by unfold radErr; positivity

theorem tiny_bound (ht : s ≤ tiny q) : (10:ℝ)^16 * s ≤ (J q)^2 := by
  rw [tiny,areaC,le_div_iff₀ (by positivity),mul_comm] at ht
  exact ht

theorem err_le (hj : 0 < J q) (hp : 0 < s) (ht : s ≤ tiny q) : radErr q s ≤ s/2 := by
  rw [radErr]
  field_simp
  linarith [tiny_bound ht]

theorem small_radius (hj : 0 < J q) (hr : 0 < r) (ht : r ≤ 2*tiny q) :
    2*r/J q ≤ J q / 4 := by
  have h₁ : r/2 ≤ tiny q := by linarith
  rw [div_le_iff₀ hj]
  linarith [tiny_bound h₁]

theorem ellipses_disjoint (hj : 0 < J q) (hr : 0 < r) (ht : r ≤ 2*tiny q) :
    Disjoint (ellipse q (center q false) r) (ellipse q (center q true) r) := by
  apply Set.disjoint_left.mpr
  intro k hk hl
  have h := (center_distance q).trans (norm_sub_le_norm_sub_add_norm_sub _ k _)
  rw [norm_sub_rev (center q false)] at h
  linarith [ellipse_close hj hk,ellipse_close hj hl,small_radius hj hr ht]

theorem ellipse_zone (hq : q ∈ curve) (hj : 0 < J q) (hr : 0 < r) (ht : r ≤ 2*tiny q)
    (d : Bool) : ellipse q (center q d) r ⊆ zone := by
  intro k hk
  have h := (ellipse_close hj hk).trans (small_radius hj hr ht)
  have h₁ := (dx_le _).trans h
  have h₂ := (dy_le _).trans h
  simp only [Prod.fst_sub,Prod.snd_sub,abs_le] at h₁ h₂
  obtain ⟨hu,hv⟩ := center_angle hq d
  rw [abs_le] at hu hv
  have := J_le q
  have := pi_gt_three
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem ellipses_zone (hq : q ∈ curve) (hj : 0 < J q) (hr : 0 < r) (ht : r ≤ 2*tiny q) :
    ellipses q r ⊆ zone :=
  Set.union_subset (ellipse_zone hq hj hr ht _) (ellipse_zone hq hj hr ht _)

theorem ellipses_finite (hq : q ∈ curve) (hj : 0 < J q) (hr : 0 < r) (ht : r ≤ 2*tiny q) :
    (𝕍 : Measure Momentum) (ellipses q r) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono (ellipses_zone hq hj hr ht)) zone_compact.measure_lt_top).ne

theorem ellipses_area (hq : q ∈ curve) (hj : 0 < J q) (hr : 0 < r) (ht : r ≤ 2*tiny q) :
    MeasureTheory.volume.real (ellipses q r) = 2*π*r^2/J q := by
  have hf (d : Bool) : (𝕍 : Measure Momentum) (ellipse q (center q d) r) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (ellipse_zone hq hj hr ht d)) zone_compact.measure_lt_top).ne
  rw [ellipses,measureReal_union (ellipses_disjoint hj hr ht) (ellipse_measurable _ _ _)
    (hf false) (hf true),ellipse_measure hj _ hr,ellipse_measure hj _ hr]
  ring

theorem ellipses_upper (hq : q ∈ curve) (hj : 0 < J q) (ht : s ≤ tiny q) :
    sublevel q s ⊆ ellipses q (s+radErr q s) := by
  intro k hk
  have h : radius q k ≤ s := hk.2
  obtain ⟨d,hd⟩ := recover_tiny hq hj hk.1 h ht
  have hh := (abs_le.mp (pair_taylor hq k d)).1
  have h₁ : k ∈ ellipse q (center q d) (s+radErr q s) := by
    change linLength _ _ ≤ _
    rw [radErr]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hd 2]
  cases d
  · exact Or.inl h₁
  · exact Or.inr h₁

theorem ellipses_lower (hq : q ∈ curve) (hj : 0 < J q) (hp : 0 < s) (ht : s ≤ tiny q) :
    ellipses q (s-radErr q s) ⊆ sublevel q s := by
  have hr : 0 < s-radErr q s := by linarith [err_le hj hp ht]
  have hh : s-radErr q s ≤ 2*tiny q := by linarith [err_nonneg q s]
  have h (d : Bool) : ellipse q (center q d) (s-radErr q s) ⊆ sublevel q s := by
    intro k hk
    have hd : ‖k-center q d‖ ≤ 10000*s/J q := by
      apply (ellipse_close hj hk).trans
      exact div_le_div_of_nonneg_right (by linarith [err_nonneg q s]) hj.le
    refine ⟨ellipse_zone hq hj hr hh d hk,?_⟩
    change radius q k ≤ s
    change linLength q (k-center q d) ≤ _ at hk
    rw [radErr] at hk
    linarith [(abs_le.mp (pair_taylor hq k d)).2,pow_le_pow_left₀ (norm_nonneg _) hd 2]
  exact Set.union_subset (h _) (h _)

theorem area_two_sided (hq : q ∈ curve) (hj : 0 < J q) (hp : 0 < s) (ht : s ≤ tiny q) :
    2*π*(s-radErr q s)^2/J q ≤ area q s ∧ area q s ≤ 2*π*(s+radErr q s)^2/J q := by
  have h := err_le hj hp ht
  have h' := err_nonneg q s
  have hr : 0 < s-radErr q s := by linarith
  have hr' : 0 < s+radErr q s := by linarith
  have hb : s+radErr q s ≤ 2*tiny q := by linarith
  rw [←ellipses_area hq hj hr (by linarith),←ellipses_area hq hj hr' hb]
  exact ⟨measureReal_mono (ellipses_lower hq hj hp ht) (sublevel_finite q s),
    measureReal_mono (ellipses_upper hq hj ht) (ellipses_finite hq hj hr' hb)⟩

theorem area_diff {x a r b : ℝ} (hr : 0 ≤ r) (ht : r ≤ a)
    (hb : 0 ≤ b) (hx : b*(a-r)^2 ≤ x) (hy : x ≤ b*(a+r)^2) :
    |x-b*a^2| ≤ b*(3*a*r) := by
  rw [abs_le]
  have le : (a+r)^2 ≤ a^2+3*a*r := by nlinarith
  have ge : a^2-3*a*r ≤ (a-r)^2 := by nlinarith
  constructor <;> linarith [mul_le_mul_of_nonneg_left le hb,mul_le_mul_of_nonneg_left ge hb]

theorem sharp_area (hq : q ∈ curve) (hj : 0 < J q) : SharpArea q := by
  intro s hp ht
  obtain ⟨hl,hu⟩ := area_two_sided hq hj hp ht
  rw [mul_div_right_comm] at hl hu
  rw [mul_div_right_comm (2*π)]
  refine (area_diff (err_nonneg q s) (by linarith [err_le hj hp ht])
    (by positivity) hl hu).trans ?_
  rw [radErr,areaC]
  field_simp
  linarith [pi_lt_four]

end Mid
end LZ
end Moat
