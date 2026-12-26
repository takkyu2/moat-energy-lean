module

public import Moat.OffsetLinear
public import Moat.OffsetTrigonometry
public import Moat.OffsetCompare

/-! # Linearization of a momentum-conserving triple with two retained noncarrier legs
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

structure Patch (x : ℝ) (L : ℕ) [NeZero L] (α B w : ℝ) (e : Arc) (u : ℝ × ℝ)
    (D : Momentum) (P j : Site L) : Prop extends Hit x L α B w e u P where
  offset : D ∈ plane w j
  localize : closeToTip x w j

structure Both (x : ℝ) (L : ℕ) [NeZero L] (α B w : ℝ) (e : Arc) (u : ℝ × ℝ)
    (D : Momentum) (P j : Site L) : Prop extends Patch x L α B w e u D P j where
  retained : Far α B w (other P j)

def region (x α B w : ℝ) (P j : Site L) :=
  Far α B w P ∧ Far α B w (other P j) ∧ closeToTip x w j

variable (h : Patch x L α B w e u D P j)
include h

theorem Patch.tip (hL : 4 ∣ L) : |radialIndex w (Duet.tip L+j) - -D.1| ≤ x^35 := by
  have hh := linearize h.toScale h.localize h.offset
    (show ‖Q - Q‖ ≤ x^320 by rw [sub_self,norm_zero]; exact pow_nonneg h.pos.le _)
  rw [tip_g,zero_div,sub_zero,tip_shift] at hh
  rw [radialIndex,←(carrier_rep hL j).band]
  exact hh

theorem Patch.partner :
    |radialIndex w (other P j) - moved D (arc e u.1) u.2| ≤ x^34 := by
  have hh := linearize h.toScale h.localize h.offset
    (show ‖land P - arc e u.1‖ ≤ x^320 by rw [norm_sub_rev];exact h.params.move)
  rw [←other_band, (actual_rep P).band] at hh
  have ht := h.index
  unfold radialIndex at ht
  rw [radialIndex,moved,abs_le]
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp ht,h.mono (i:=35) (j:=36),
    h.drop (i:=34) (j:=35) (C:=2)]

theorem Patch.partner_cost :
    |cost (momentum (other P j))-cost (arc e u.1)| ≤ x^318 := by
  rw [other_cost]
  have hh : ‖land P+land j-arc e u.1‖ ≤ 2*x^320 := by
    rw [add_sub_right_comm]
    refine (norm_add_le ..).trans ?_
    rw [norm_sub_rev]
    linarith only [h.params.move,Offset.near h.toScale h.localize,h.mono (i:=320) (j:=793)]
  exact (Drift.cost_lip ..).trans (by
    linarith only [hh,h.drop (i:=318) (j:=320) (C:=32)])

theorem Patch.tip_cost (hL : 4 ∣ L) :
    cost (momentum (Duet.tip L + j)) ≤ x^792 := by
  rw [←(carrier_rep hL j).mass]
  have hh := Drift.cost_lip (Q+land j) Q
  rw [add_sub_cancel_left,Offset.tip_cost,sub_zero] at hh
  exact (le_abs_self _).trans (hh.trans
    ((mul_le_mul_of_nonneg_left (Offset.near h.toScale h.localize) (by norm_num)).trans
      (h.drop (i:=792))))

theorem Patch.window : (D,u) ∈ box x :=
  mem_box (Offset.range h.toScale h.localize h.offset)
    (h.strip.trans (by linarith only [h.bound,show 2/x=2*(1/x) by ring]))

end Offset
end Moat
