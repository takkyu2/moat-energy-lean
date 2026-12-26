module

public import Moat.OffsetAxis

/-! # A uniform vanishing bound for the radial mass lost by the two cuts
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Offset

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

def waste (α B w : ℝ) (P : Site L) :=
  if Far α B w P then 0 else Track.weight w P
def wasteBound (α B : ℝ) := 24000000*α + 128000/B

omit [NeZero L] in
theorem waste_pos (α B w : ℝ) (P : Site L) : 0 ≤ waste α B w P := by
  unfold waste; split
  · exact le_rfl
  exact Track.weight_pos ..

theorem all_weight (hw : 0 < w) (hl : 1 ≤ w*L) :
    ∑ P : Site L, Track.weight w P ≤ 32000*w*𝑽 := by
  have he : 1 ≤ (8:ℝ)*L := by
    have : (1:ℝ) ≤ L := by exact_mod_cast (NeZero.one_le : 1 ≤ L)
    linarith
  have hh := Track.weight_sum hw (by norm_num : (0:ℝ)<8) hl he (0:Site L)
  rw [show Track.ball (0:Site L) 8 = univ from
    filter_true_of_mem (fun P _ => global_gap ..)] at hh
  exact hh.trans_eq (by ring)

omit [NeZero L] in
theorem outer_weight (hw : 0 < w) (hB : 0 < B) (hp : B*w ≤ height P) :
    Track.weight w P ≤ 4/B^2 * Track.weight (B*w) P := by
  have hh := height_nonneg P
  have he : w/(w+height P) ≤ 2/B * (B*w/(B*w+height P)) := by
    field_simp
    linarith only [hp,hw]
  rw [Track.weight,Track.weight,show 4/B^2 = (2/B)^2 by rw [div_pow];norm_num,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) he _

theorem waste_le (hL : 4 ∣ L) (h : Scale x L α B w) (P : Site L) :
    waste α B w P ≤ fringe α w P + 4/B^2 * Track.weight (B*w) P := by
  have he := mul_nonneg (by positivity : 0 ≤ 4/B^2) (Track.weight_pos (B*w) P)
  unfold waste
  split
  · exact add_nonneg (fringe_pos ..) he
  rename_i hn
  by_cases hp : height P ≤ B*w
  · have hh : ¬∀ o, α ≤ jac o P := fun hx => hn ⟨hx,hp⟩
    obtain ⟨o,ho⟩ := not_forall.mp hh
    exact (fringe_le hL h hp (lt_of_not_ge ho)).trans (le_add_of_nonneg_right he)
  exact (outer_weight h.width h.range (le_of_not_ge hp)).trans (le_add_of_nonneg_left (fringe_pos ..))

theorem waste_sum (hL : 4 ∣ L) (h : Scale x L α B w) :
    ∑ P : Site L, waste α B w P ≤ wasteBound α B*w*𝑽 := by
  have hb := h.range
  refine (sum_le_sum fun P _ => waste_le hL h P).trans ?_
  rw [sum_add_distrib,←mul_sum]
  refine (add_le_add (fringe_sum h) (mul_le_mul_of_nonneg_left
    (all_weight (mul_pos hb h.width) (enough_band h)) (by positivity : 0 ≤ 4/B^2))).trans_eq ?_
  rw [wasteBound]
  field_simp
  ring

end Offset
end Moat
