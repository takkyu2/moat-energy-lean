module

public import Moat.LimeTrade
public import Moat.TilesAsymptotic
public import Moat.FluxRows
public import Moat.Tariff

/-! # Row prices for the diagonal and the transverse exchange terms
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lime
open Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k l v q P : Site L}
    {r w a σ t τ e δ α B D : ℝ}
    {E : Type*} [NormedAddCommGroup E]
    {U V : Site L → Site L → E} {F : Site L → Site L → Site L → E}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)

open Moat.Shear
variable {o : Bool} {J g h m : Site L → Site L → ℝ}

def bill (g : Site L → Site L → ℝ) (U : Site L → Site L → E) :=
  2/𝑉 * ∑ v, ∑ P, g P v * ‖U P v‖^2

def direct (σ : ℝ) (P v : Site L) :=
  (∑ q, propagator σ q (P-q) v) / 𝑉

def left (σ w : ℝ) (P v : Site L) :=
  (∑ q, tax w v*Track.weight w q*propagator σ q (P-q) v) / 𝑉

def rate (w r : ℝ) := log (1/w)/(π*r)
def toll (σ w r : ℝ) (v : Site L) :=
  10^70/r*(tax w v*PairLog.loss r w (PairLog.radius σ v))

theorem diag (σ : ℝ) (U : Site L → Site L → E) :
    diagonal σ U = bill (direct σ) U := by
  rw [diagonal,regroup,bill]
  have hv := volume_pos L
  simp only [direct,add_sub_cancel,mul_sum,sum_div,div_mul_eq_mul_div,sum_mul]
  refine sum_congr rfl fun v _ => sum_congr rfl fun P _ => sum_congr rfl fun k _ => ?_
  field_simp

theorem row (σ w : ℝ) (U : Site L → Site L → E) :
    levy σ w U = bill (left σ w) U := by
  rw [levy,regroup,bill]
  have hv := volume_pos L
  simp only [left,add_sub_cancel,mul_sum,sum_div,div_mul_eq_mul_div,sum_mul]
  refine sum_congr rfl fun v _ => sum_congr rfl fun P _ => sum_congr rfl fun k _ => ?_
  field_simp

theorem bill_le (h : ∀ P v, U P v ≠ 0 → g P v ≤ m P v) :
    bill g U ≤ bill m U := by
  have hv := volume_pos L
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => sum_le_sum fun P _ => ?_) (by positivity)
  by_cases hz : U P v = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_right (h P v hz) (sq_nonneg _)

theorem bill_sum (g m : Site L → Site L → ℝ) (U : Site L → Site L → E) :
    bill (fun P v => g P v+m P v) U = bill g U+bill m U := by
  simp only [bill,add_mul,sum_add_distrib,mul_add]

theorem nonneg (h : ∀ P v, U P v ≠ 0 → 0 ≤ g P v) : 0 ≤ bill g U := by
  simpa only [bill,zero_mul,sum_const_zero,mul_zero] using
    (bill_le (g:=fun _ _ => 0) h)

theorem direct_bare (hv : σ^2 ≤ height v^2) (P : Site L) :
    direct σ P v = Tiles.bare P (Tariff.band v) := by
  rw [direct,Tiles.bare]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  have he : σ^2 ≤ sumSq q (P-q) v :=
    hv.trans (le_add_of_nonneg_left (by positivity))
  rw [PairLog.physical he]
  simp only [sumSq,height,sq_abs,Tariff.band,Duet.band,one_div]

end Lime
end Moat
