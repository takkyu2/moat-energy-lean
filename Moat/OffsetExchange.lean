module

public import Moat.OffsetRemote

/-! # Discarded exchange outside the expanding carrier chart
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

theorem other_sum (P : Site L) (f : Site L → ℝ) :
    ∑ j, f (other P j) = ∑ l, f l := by
  refine Fintype.sum_equiv (Equiv.subLeft (-P)) _ _ fun j => ?_
  rw [Equiv.subLeft_apply,other,show -(P+j) = -P-j by abel]

theorem exchange_sum (hL : 4 ∣ L) (h : Scale x L α B w) (P : Site L) :
    ∑ j, |remote x α B w j P| ≤ 8*10^50*x^2*w^2*𝑽 * keep α B w P := by
  by_cases hp : Far α B w P
  · refine (sum_le_sum fun j _ => remote_le hL h j P).trans ?_
    rw [←mul_sum,other_sum]
    unfold major
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,keep,ite_eq_left hp]
    exact (mul_le_mul_of_nonneg_left (far_sum hL h hp) (by positivity :
      0 ≤ 2*w^2)).trans_eq (by ring)
  simp [remote,keep,hp]

theorem keep_count (h : Scale x L α B w) :
    ∑ P : Site L, keep α B w P ≤ 6400*(B*w)*𝑽 := by
  have h₀ : 1 ≤ (8:ℝ)*L := by
    have : (1:ℝ) ≤ L := by exact_mod_cast (NeZero.one_le : 1 ≤ L)
    linarith
  have hm := Track.ball_shell (mul_pos h.range h.width) (enough_band h)
    (by norm_num : (0:ℝ) < 8) h₀ (0:Site L)
  unfold keep
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans (hm.trans_eq (by ring))
  intro p hp
  exact mem_filter.mpr ⟨mem_shell.mpr (mem_filter.mp hp).2.2,global_gap ..⟩

theorem exchange_remote (hL : 4 ∣ L) (h : Scale x L α B w) :
    |avg w (remote (L:=L) x α B w)| ≤ 10^56*x := by
  have hv := volume_pos L
  have hx := h.pos
  have hw := h.width
  rw [avg,abs_div,abs_of_pos (by positivity : 0 < w^3*𝑽^2),div_le_iff₀ (by positivity),
    sum_comm]
  refine (abs_sum_le_sum_abs ..).trans
    ((sum_le_sum fun P _ => (abs_sum_le_sum_abs ..).trans (exchange_sum hL h P)).trans ?_)
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left (keep_count h) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h.bound hw.le) (by norm_num : (0:ℝ) ≤ 6400)) hv.le)
    (by positivity : 0 ≤ 8*10^50*x^2*w^2*𝑽)).trans ?_
  field_simp
  norm_num

end Offset
end Moat
