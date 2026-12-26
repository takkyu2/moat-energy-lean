module

public import Moat.FeatherMajor
public import Moat.FeatherMesh

/-! # Pointwise limits of the sampled endpoint rows after integrating the retained leg
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Feather

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L]
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q k : Momentum} {a b c d r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

variable {j i P : Site L} {D v : Momentum} {U : Momentum × ℝ × ℝ}
variable {W : Site L → Site L → ℝ}

variable {d : Momentum → ℝ}

variable {l k p : Site L} {C t₀ δ τ : ℝ}
local notation "𝑺" => Duet.tip L

open Offset

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {X A Y W : ι → ℝ} {P : ι → ℕ} [∀ i, NeZero (P i)]


theorem first_limit (hx : Tendsto X l (𝓝 0)) (ha : Tendsto A l (𝓝 0))
    (hb : Tendsto Y l atTop)
    (h : ∀ᶠ i in l, Scale (X i) (P i) (A i) (Y i) (W i) ∧ 4 ∣ P i ∧ Tame (1/X i) d) (e : Arc) (D : Momentum) :
    Tendsto (fun i => ∫ u, sheet e (W i) (entry (L:=P i) (X i) (A i) (Y i) (W i) d) (D,u) ∂chartMeasure) l
      (𝓝 (∫ u, chart d e D u ∂chartMeasure)) := by
  refine tendsto_integral_filter_of_dominated_convergence (major d e D)
    (h.mono fun _ hi => (slices hi.1.width _ e D).aestronglyMeasurable)
    (h.mono fun _ hi => ?_) ((chart_test (fun v => |d v|) e D).const_mul _) ?_
  · filter_upwards [LZ.chart_inside] with u hu
    exact dominate hi.2.1 hi.1 hi.2.2 e D hu
  filter_upwards [LZ.chart_inside] with u hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz := hx.pow 19
  rw [zero_pow (by decide : 19 ≠ 0)] at hz
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [h,ha.eventually (gt_mem_nhds (show 0 < u.1^2/8 by have := hu.1;positivity)),
    hb.eventually (eventually_ge_atTop (2*(|u.2|+2*‖D‖)))] with i hi hi' hi''
  have ht : Offset.inner (A i) (Y i) (D,u) := ⟨by linarith,by linarith⟩
  exact (Real.norm_eq_abs _).trans_le (restricted hi.1 hi.2.1 hi.2.2 e hu ht)

theorem row_limit (hx : Tendsto X l (𝓝 0)) (ha : Tendsto A l (𝓝 0))
    (hb : Tendsto Y l atTop)
    (h : ∀ᶠ i in l, Scale (X i) (P i) (A i) (Y i) (W i) ∧ 4 ∣ P i ∧ Tame (1/X i) d) (D : Momentum) :
    Tendsto (fun i => sample (W i) (row (W i) (entry (L:=P i) (X i) (A i) (Y i) (W i) d)) D) l
      (𝓝 (N D + d D*K D)) := by
  rw [←integrated d D]
  refine (tendsto_finsetSum _ (fun e _ => first_limit hx ha hb h e D)).congr' ?_
  filter_upwards [h] with i hi
  exact assemble hi.1 (fun _ _ hn => (active hn).1) D

omit [l.IsCountablyGenerated] in
theorem offset_limit (hx : Tendsto X l (𝓝 0)) (hb : Tendsto Y l atTop)
    (h : ∀ᶠ i in l, Scale (X i) (P i) (A i) (Y i) (W i)) (D : Momentum) :
    Tendsto (fun i => sample (W i) (fun j : Site (P i) => ‖location (W i) j‖) D) l (𝓝 ‖D‖) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz := hx.pow 36
  rw [zero_pow (by decide : 36 ≠ 0)] at hz
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [h,hb.eventually (eventually_ge_atTop ‖D‖)] with i hi he
  obtain ⟨j,hj,_⟩ := choose_offset hi he
  rw [sample_value hj,Real.norm_eq_abs]
  exact (abs_norm_sub_norm_le ..).trans (close hi hj)

theorem weighted_limit (hx : Tendsto X l (𝓝 0)) (ha : Tendsto A l (𝓝 0))
    (hb : Tendsto Y l atTop)
    (h : ∀ᶠ i in l, Scale (X i) (P i) (A i) (Y i) (W i) ∧ 4 ∣ P i ∧ Tame (1/X i) d) (D : Momentum) :
    Tendsto (fun i => sample (W i) (loadRow (W i) (row (W i) (entry (L:=P i) (X i) (A i) (Y i) (W i) d))) D) l
      (𝓝 (bill d D)) := by
  have ht := offset_limit hx hb (h.mono fun _ hi => hi.1) D
  simp only [separate,bill]
  exact ((row_limit hx ha hb h D).pow 2).mul (ht.const_add 1)

end Feather
end Moat
