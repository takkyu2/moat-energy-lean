module

public import Moat.Chord
public import Moat.StripMeasure

/-! # Uniform O(s²/J) area of all two-particle sublevels
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

namespace Mid

variable {q k l : Momentum} {s : ℝ}

def Half (u : Bool) (x : ℝ) : Prop := sign u*x ∈ Set.Icc 0 π

theorem half_choose {x : ℝ} (h : |x| ≤ π) : ∃ u, Half u x := by
  rcases le_total 0 x with hx|hx
  · exact ⟨false,by simpa [Half,sign] using And.intro hx ((abs_le.mp h).2)⟩
  · exact ⟨true,by simp [Half,sign]; constructor <;> linarith [(abs_le.mp h).1]⟩

theorem half_distance {x y : ℝ} {u : Bool} (hx : Half u x) (hy : Half u y) :
    |x-y| ≤ π := by
  have h : |sign u*x - sign u*y| ≤ π := by
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  rwa [←mul_sub,abs_mul,abs_sign,one_mul] at h

theorem fiber {x y : ℝ} {u : Bool} (hx : Half u x) (hy : Half u y) (hp : 0 ≤ s)
    (h₁ : |cos x| ≤ 3/4) (hd : |cos x-cos y| ≤ 2*s) :
    |x-y| ≤ 96*s := by
  have hs : 1/2 ≤ sin (sign u*x) := by
    have hh := sin_sq_add_cos_sq (sign u*x)
    rw [cos_sign] at hh
    nlinarith [sin_nonneg_of_mem_Icc hx,sq_abs (cos x),abs_nonneg (cos x)]
  have hv := circle_dist (show cos (sign u*y)^2 + sin (sign u*y)^2 =
      cos (sign u*x)^2 + sin (sign u*x)^2 by
        linarith [sin_sq_add_cos_sq (sign u*y),sin_sq_add_cos_sq (sign u*x)])
    (abs_cos_le_one _) (abs_cos_le_one _) hs
  rw [abs_of_nonneg (sin_nonneg_of_mem_Icc hy),sin_sign,sin_sign,←mul_sub,abs_mul,abs_sign,
    one_mul,cos_sign,cos_sign,abs_sub_comm (sin y),abs_sub_comm (cos y)] at hv
  have h₂ : |x-y| ≤ 3*π/2 := by linarith [pi_pos,half_distance hx hy]
  have he := recover (show 0 ≤ 8*s by positivity) zero_le_one h₂
    (by linarith) (by linarith)
  linarith

abbrev Slice := Bool × Bool × Bool × Bool × Bool

def piece (q : Momentum) (s : ℝ) (i : Slice) : Set Momentum :=
  {k | k ∈ sublevel q s ∧ Window q k s i.1 i.2.1 ∧
    Half i.2.2.1 k.1 ∧ Half i.2.2.2.1 k.2 ∧
    (if i.2.2.2.2 then |cos k.1| else |cos k.2|) ≤ 3/4}

theorem piece_measurable (q : Momentum) (s : ℝ) (i : Slice) : MeasurableSet (piece q s i) := by
  have hw : MeasurableSet {k | Window q k s i.1 i.2.1} := by
    unfold Window X U Y V
    simp only [Set.ofPred_and]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)) <;>
      apply measurableSet_le <;> fun_prop
  have h₁ : MeasurableSet {k : Momentum | Half i.2.2.1 k.1} :=
    measurableSet_Icc.preimage (f := fun k : Momentum => sign i.2.2.1*k.1) (by fun_prop)
  have h₂ : MeasurableSet {k : Momentum | Half i.2.2.2.1 k.2} :=
    measurableSet_Icc.preimage (f := fun k : Momentum => sign i.2.2.2.1*k.2) (by fun_prop)
  simp only [piece,Set.ofPred_and]
  refine (sublevel_measurable q s).inter (hw.inter (h₁.inter (h₂.inter ?_)))
  by_cases he : i.2.2.2.2 = true <;> simp only [he,ite_true] <;>
    apply measurableSet_le <;> fun_prop

theorem piece_cover (hq : q ∈ curve) (hj : 0 < J q) (hu : s ≤ 1/4) :
    sublevel q s ⊆ ⋃ i ∈ (univ : Finset Slice), piece q s i := by
  intro k hk
  have hs : radius q k ≤ s := hk.2
  obtain ⟨r,d,_,hw⟩ := windows hq hj hs
  obtain ⟨u,hu'⟩ := half_choose (abs_le.mpr hk.1.1)
  obtain ⟨v,hv'⟩ := half_choose (abs_le.mpr hk.1.2)
  have hg := abs_le.mp ((radius_legs q k).1.trans hs)
  unfold g at hg
  rcases le_total (cos k.1) (cos k.2) with hl | hl
  · exact Set.mem_iUnion₂.mpr ⟨(r,d,u,v,true),mem_univ _,hk,hw,hu',hv',abs_le.mpr
      ⟨by linarith [cos_le_one k.2],by linarith⟩⟩
  · exact Set.mem_iUnion₂.mpr ⟨(r,d,u,v,false),mem_univ _,hk,hw,hu',hv',abs_le.mpr
      ⟨by linarith [cos_le_one k.1],by linarith⟩⟩

theorem close_g (hk : k ∈ sublevel q s) (hl : l ∈ sublevel q s) : |g k-g l| ≤ 2*s :=
  (abs_sub _ _).trans (by linarith [(radius_legs q k).1.trans hk.2,(radius_legs q l).1.trans hl.2])

theorem piece_area (hq : q ∈ curve) (hj : 0 < J q) (hp : 0 < s) (i : Slice) :
    MeasureTheory.volume.real (piece q s i) ≤ 2*(20000*s/J q)*(2*(96*s)) := by
  have hz : piece q s i ⊆ zone := fun _ h => h.1.1
  by_cases he : i.2.2.2.2 = true
  · refine area_fibers' (piece_measurable _ _ _) hz (by positivity) (by positivity) ?_ ?_
    · intro k hk l hl
      exact (window_width hq hj hp.le hk.2.1 hl.2.1).2
        (half_distance hk.2.2.2.1 hl.2.2.2.1)
    · intro k hk l hl h
      have ha := hk.2.2.2.2
      rw [ite_eq_left he] at ha
      apply fiber hk.2.2.1 hl.2.2.1 hp.le ha
      simpa only [g,h,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] using close_g hk.1 hl.1
  · refine area_fibers (piece_measurable _ _ _) hz (by positivity) (by positivity) ?_ ?_
    · intro k hk l hl
      exact (window_width hq hj hp.le hk.2.1 hl.2.1).1
        (half_distance hk.2.2.1 hl.2.2.1)
    · intro k hk l hl h
      have ha := hk.2.2.2.2
      rw [ite_eq_right he] at ha
      apply fiber hk.2.2.2.1 hl.2.2.2.1 hp.le ha
      simpa only [g,h,sub_sub_sub_cancel_right,add_sub_add_left_eq_sub] using close_g hk.1 hl.1

theorem wide_area (hq : q ∈ curve) (hj : 0 < J q) : WideArea q := by
  intro s hs
  rcases le_total s (1/4) with hu|hu
  · have hz : (⋃ i ∈ (univ : Finset Slice), piece q s i) ⊆ zone := by
      intro k hk
      obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hk
      exact hi.1.1
    calc
      _ ≤ _ := measureReal_mono (piece_cover hq hj hu)
        (lt_of_le_of_lt (measure_mono hz) zone_compact.measure_lt_top).ne
      _ ≤ _ := measureReal_biUnion_finset_le univ (piece q s)
      _ ≤ ∑ _ : Slice, 2*(20000*s/J q)*(2*(96*s)) :=
        sum_le_sum fun i _ => piece_area hq hj hs i
      _ ≤ _ := by
        norm_num [Slice,areaC]
        field_simp
        norm_num
  · apply (area_bound q s).trans
    rw [volume_zone,le_div_iff₀ hj]
    have hπ := pow_le_pow_left₀ (by positivity : 0 ≤ 2*π)
      (by linarith [pi_lt_four] : 2*π ≤ 8) 2
    unfold areaC
    nlinarith [mul_le_of_le_one_right (sq_nonneg (2*π)) (J_le q)]

end Mid
end LZ
end Moat
