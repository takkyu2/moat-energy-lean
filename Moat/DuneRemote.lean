module

public import Moat.CoveFixed
public import Moat.OffsetExchange

/-! # Exchange away from the axial chart for a massless resolvent
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dune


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

variable {l k : Site L} {C t₀ δ τ p : ℝ}
local notation "𝑺" => Duet.tip L

open Moat.Offset
local notation "𝑶" => Loam.cut p w
local notation "𝒖" => other P j
local notation "𝑯" => Scale x L (p^6) (1/p) w

def outside (x p w : ℝ) (j P : Site L) :=
  if Loam.cut p w P ∧ Loam.cut p w (other P j) ∧ ¬ closeToTip x w j then
    2*value w P*value w (other P j)/Cove.denom w j P else 0

theorem remote_le (hL : 4 ∣ L) (h : Scale x L (p^6) (1/p) w) (j P : Site L) :
    |outside x p w j P| ≤ 2*w^2*Offset.major x (p^6) (1/p) w P (other P j) := by
  rw [outside]
  split
  · rename_i ht
    obtain ⟨h₁,h₂,hh⟩ := ht
    have hp := h₁.1
    have hl := h₂.1
    have hk : depth x w < height (𝑺+j) :=
      lt_of_not_ge fun he => hh (retained_center hL h hp hl he)
    have hw := h.width
    have hq := (depth_pos h).trans hk
    have he : Offset.radius x w P (other P j) = height (𝑺+j) := by
      rw [Offset.radius,PairLog.depth,tip_sum,max_eq_right ((hl.2.trans (depth_lo h)).trans hk.le),
        max_eq_right hk.le]
    have hu : other P j ∈ wide x w P := mem_sdiff.mpr ⟨mem_univ _,fun ht =>
      (not_le.mpr hk) (he ▸ (mem_filter.mp ht).2)⟩
    have hb : height (𝑺+j)^2 ≤ w^2 * Cove.denom w j P := by
      rw [Balsa.radial hw, mul_pow,sq_abs]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (add_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)
    have hn : 0 < Cove.denom w j P := pos_of_mul_pos_right ((sq_pos_of_pos hq).trans_le hb)
      (sq_nonneg w)
    rw [abs_div,abs_of_pos hn,Offset.major,ite_eq_left hu,keep,ite_eq_left hl,he,←mul_div_assoc,
      mul_one,div_le_div_iff₀ hn (sq_pos_of_pos hq)]
    exact (mul_le_mul_of_nonneg_right (value_sq h.alpha hp hl) (sq_nonneg _)).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hb (by norm_num))
  rw [abs_zero]
  exact mul_nonneg (by positivity) (major_nonneg ..)

end Dune
end Moat
