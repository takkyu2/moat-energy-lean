module

public import Moat.OffsetLimit

/-! # Exact pair template and three-body source in finite-box units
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

def norm (L : ℕ) [NeZero L] (α B w : ℝ) :=
  normAvg w (pick (L:=L) α B w Gauge.principal)

def share (L : ℕ) [NeZero L] (α B w : ℝ) (o : Bool) :=
  normAvg w (pick (L:=L) α B w (Gauge.half o))

def pair (α B w A t : ℝ) (P : Site L) :=
  A*t^2/(w*𝑽) * pick α B w Gauge.principal P

def force (α B w A t : ℝ) (d : Momentum → ℝ) (P : Site L) :=
  A*t*w/𝑽 * source α B w d P

theorem even (α B w A t : ℝ) (P : Site L) : pair α B w A t (-P) = pair α B w A t P := by
  have he : cost (momentum (-P)) = cost (momentum P) := by
    change 4*π*jac false (-P) = 4*π*jac false P
    rw [Sill.jac_neg]
  have hh : Far α B w (-P) ↔ Far α B w P :=
    ⟨fun hn => by simpa using far_opp hn,far_opp⟩
  simp only [pair,pick,trim,Gauge.principal,radialIndex,hh,he,Duet.reflect]

theorem mass (L : ℕ) [NeZero L] (α B w A t : ℝ) :
    ∑ P : Site L, pair α B w A t P = A*t^2*norm L α B w := by
  unfold norm pair normAvg
  rw [←mul_sum]
  ring

omit [NeZero L] in
theorem half_false (hw : 0 < w) (α B : ℝ) (P : Site L) :
    (Duet.band P * pick α B w Gauge.principal P)^2 = w^2*pick α B w (Gauge.half false) P := by
  simp only [pick,trim,Gauge.principal,Gauge.half,part,resp,radialIndex,Bool.false_eq_true,↓reduceIte]
  split
  · field_simp
  simp

theorem half_true (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame (1/x) d) (P : Site L) :
    source α B w d P * pick α B w Gauge.principal P = pick α B w (Gauge.half true) P := by
  by_cases hp : Far α B w P
  · have he : endpointAt w d P = 0 := by
      by_contra hn
      have hh := end_disjoint (j:=P-𝑺) hL h hd hn
      rw [add_sub_cancel] at hh
      exact hh hp
    have hc : 0 < cost (momentum P) := (h.pos.trans_le (far_jac h hp)).trans_le (J_le_cost (momentum P))
    rw [source,Pi.add_apply,he,add_zero,zed,pick_value hp,pick_value hp,pick_value hp]
    simp only [Z,radial,Gauge.principal,Gauge.half,part,↓reduceIte]
    field_simp
  simp [pick,trim,hp]

omit [NeZero L] in
theorem positive (w : ℝ) (P : Site L) : 0 ≤ Tiles.mass w P := by
  unfold Tiles.mass cost J; positivity

theorem compatible (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame (1/x) d)
    (A t : ℝ) (P : Site L) (he : 𝑫 P = 0) :
    force α B w A t d P = 0 := by
  obtain ⟨hp,hm⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (positive w P)).mp he
  have hn : ¬Far α B w P := by
    intro hf
    have hc : 0 < cost (momentum P) := (h.pos.trans_le (far_jac h hf)).trans_le (J_le_cost (momentum P))
    exact (mul_pos (pow_pos h.width 2) hc).ne' hm
  have hj : endpointAt w d P = 0 := by
    by_contra hz
    have ht := end_floor (j:=P-𝑺) hL h hd le_rfl hz
    rw [add_sub_cancel,radialIndex,sq_eq_zero_iff.mp hp,zero_div,abs_zero,mul_zero] at ht
    exact zero_lt_one.not_ge ht
  rw [force,source,Pi.add_apply,zed_zero hn,hj,add_zero,mul_zero]

end Plume
end Moat
