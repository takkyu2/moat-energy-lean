module

public import Moat.OffsetLimit

/-! # The contact trace of the entire source, including the endpoint component
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Plume

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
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

open Offset Gauge
variable {a₀ A v : ℝ} {U : Duet.Kernel L}
local notation "𝑫" => TripleSquare.dispersion (Tiles.mass w)

def trace (L : ℕ) [NeZero L] (α B w : ℝ) (d : Momentum → ℝ) :=
  normAvg w (fun P : Site L => source α B w d P ^ 2)

theorem bound (h : Scale x L α B w) (hd : Tame C d) :
    ∑ P : Site L, endpointAt w d P^2 ≤ 2304*C^4*w^2*𝑽 := by
  have ht : (∑ P : Site L, high w C (P-𝑺)) = ∑ P : Site L, high w C P :=
    Fintype.sum_equiv (Equiv.subRight 𝑺) _ _ fun _ => rfl
  refine (sum_le_sum (g:=fun P : Site L => C^2 * high w C (P-𝑺)) ?_).trans ?_
  · intro P _
    rw [endpointAt]
    by_cases hz : endpoint w d (P-𝑺) = 0
    · rw [hz,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (sq_nonneg _) (high_pos ..)
    rw [high_one h hd hz,mul_one,←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd.bound _) 2
  rw [←mul_sum,ht]
  exact (mul_le_mul_of_nonneg_left (high_sum h hd.one) (sq_nonneg C)).trans_eq (by ring)

theorem trace_error (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame C d) (hc : C ≤ 1/x) :
    |trace L α B w d - normAvg w (pick (L:=L) α B w contact)| ≤ 2304*C^4*w := by
  have hh (P : Site L) : source α B w d P ^ 2 =
      pick α B w contact P + endpointAt w d P ^ 2 := by
    rw [source,Pi.add_apply,←zed_sq]
    linear_combination 2*Offset.disjoint hL h (hd.mono hc) P
  have hw := h.width
  have hv := volume_pos L
  simp only [trace,normAvg,hh,sum_add_distrib,add_div,add_sub_cancel_left]
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  exact (bound h hd).trans_eq (by ring)

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {X A Y W T : ι → ℝ} {P : ι → ℕ} [∀ i, NeZero (P i)]


theorem trace_limit (hx : Tendsto X l (𝓝 0)) (ha : Tendsto A l (𝓝 0))
    (hb : Tendsto Y l atTop)
    (h : ∀ᶠ i in l, Scale (X i) (P i) (A i) (Y i) (W i) ∧ 4 ∣ P i) (hd : Profile d) :
    Tendsto (fun i => trace (P i) (A i) (Y i) (W i) d) l (𝓝 (contactD*phaseI^2)) := by
  obtain ⟨C,hC⟩ := tame hd
  have hs := h.mono fun _ hi => hi.1
  have hc := eventual_tame hx (hs.mono fun _ hi => hi.pos) hC
  have hw := (width_zero hx hs).const_mul (2304*C^4)
  rw [mul_zero] at hw
  have hh : Tendsto (fun i => trace (P i) (A i) (Y i) (W i) d -
      normAvg (W i) (pick (L:=P i) (A i) (Y i) (W i) contact)) l (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hw
    filter_upwards [h,hc] with i hi hiC
    exact (Real.norm_eq_abs _).trans_le (trace_error hi.2 hi.1 hC hiC)
  simpa only [sub_add_cancel,zero_add] using hh.add (contact_limit hx ha hb hs)

end Plume
end Moat
