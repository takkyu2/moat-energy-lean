module

public import Moat.FeatherTail

/-! # Linearized denominator bounds without a second angular or radial cut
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

variable (h : Patch x L α B w e u D P j)
include h

theorem lower_grid : x ≤ Offset.energy w j P :=
  (Gauge.cell_pair h.toHit).den_left.trans (energy_lower w j P)

theorem lower_limit : x ≤ a₁ D (arc e u.1) u.2 := by
  unfold a₁ a₀
  linarith only [(Gauge.cell_pair h.toHit).right,h.pos,sq_nonneg D.1,sq_nonneg u.2,
    sq_nonneg (moved D (arc e u.1) u.2)]

theorem strip : |u.2| ≤ 1/x^7 := by
  have hx := h.pos
  refine h.strip.trans ((mul_le_mul_of_nonneg_left h.bound (by norm_num : (0:ℝ)≤2)).trans ?_)
  field_simp
  simpa using h.drop (i:=0) (j:=6) (C:=2)

theorem moved_le : |moved D (arc e u.1) u.2| ≤ 5/x^7 := by
  refine (abs_add_le ..).trans ?_
  linarith only [strip h,shift_bound (arc e u.1) D,Offset.range h.toScale h.localize h.offset,
    show 5/x^7=5*(1/x^7) by ring,show 2/x^7=2*(1/x^7) by ring]

theorem high_limit : a₁ D (arc e u.1) u.2 ≤ 1/x^15 := by
  have hx := h.pos
  have ht := pow_le_pow_left₀ (abs_nonneg _) (strip h) 2
  have hd := pow_le_pow_left₀ (abs_nonneg _) ((dx_le D).trans
    (Offset.range h.toScale h.localize h.offset)) 2
  have hm := pow_le_pow_left₀ (abs_nonneg _) (moved_le h) 2
  simp only [sq_abs,div_pow,←pow_mul] at ht hd hm
  have he : 62/x^14 ≤ 1/x^15 := by field_simp; simpa using h.drop (i:=0) (j:=1) (C:=62)
  refine le_trans (b:=62/x^14) ?_ he
  unfold a₁ a₀
  linarith only [ht,hd,hm,cost_le (arc e u.1),
    (one_le_div (pow_pos hx 14)).mpr (h.cap 14),show 62/x^14=62*(1/x^14) by ring,
    show 2^2/x^14=4*(1/x^14) by ring,show 5^2/x^14=25*(1/x^14) by ring]

theorem z_floor : x^4 ≤ Z (arc e u.1) u.2 := by
  have hc := Gauge.cell_pair h.toHit
  have hx := h.pos
  have hu := pow_le_pow_left₀ (abs_nonneg _) (h.strip.trans (by linarith only [h.bound,show 2/x=2*(1/x) by ring] : 2*B ≤ 2/x)) 2
  rw [sq_abs,div_pow] at hu
  have hm : u.2^2+cost (arc e u.1) ≤ 1/x^3 := by
    refine le_trans (b:=20/x^2) ?_ ?_
    · linarith only [hu,show 2^2/x^2=4*(1/x^2) by ring,cost_le (arc e u.1),(one_le_div (pow_pos hx 2)).mpr (h.cap 2),
        show 20/x^2=20*(1/x^2) by ring]
    field_simp
    simpa using h.drop (i:=0) (j:=1) (C:=20)
  rw [Z,radial,le_div_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) (hx.trans_le hc.right))]
  refine (mul_le_mul_of_nonneg_left hm (pow_nonneg hx.le _)).trans ?_
  rw [show x^4*(1/x^3)=x by field_simp]
  exact hc.right

theorem partner_sq :
    |radialIndex w (other P j)^2 - moved D (arc e u.1) u.2 ^2| ≤ x^26 := by
  have hx := h.pos
  have hh := (one_le_div (pow_pos hx 7)).mpr (h.cap _)
  have he : |radialIndex w (other P j) + moved D (arc e u.1) u.2| ≤ 11/x^7 :=
    (abs_add_le ..).trans (by
      linarith only [moved_le h,h.partner,h.cap 34,hh,
        abs_sub_abs_le_abs_sub (radialIndex w (other P j)) (moved D (arc e u.1) u.2),
        show 5/x^7=5*(1/x^7) by ring,show 11/x^7=11*(1/x^7) by ring])
  rw [sq_sub_sq,abs_mul]
  refine (mul_le_mul he h.partner (abs_nonneg _) (by positivity)).trans ?_
  rw [show 11/x^7 * x^34 = 11*x^27 by field_simp]
  exact h.drop

end Feather
end Moat
