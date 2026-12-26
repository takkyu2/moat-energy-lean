module

public import Moat.PairLogCut

/-! # Combined diagonal and exchange charge on one row
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace PairLog

open Moat.Atlas Moat.Chords Moat.Shear
variable {L : ℕ} [NeZero L] {k l q P : Site L}
  {r t w u a b e δ s₀ T B D A d α η : ℝ}
local notation "𝑉" => volume L


variable {v m n : Site L} {σ b₀ : ℝ}

def tax (w : ℝ) (q : Site L) := ((w+height q)/w)^2

def meter (σ w : ℝ) (k l v : Site L) :=
  (1+tax w v*(Track.weight w k+Track.weight w l))*propagator σ k l v

def row (σ w : ℝ) (P v : Site L) := (∑ q, meter σ w q (P-q) v)/𝑉

omit [NeZero L] in
theorem tax_nonneg (w : ℝ) (q : Site L) : 0 ≤ tax w q := sq_nonneg _

omit [NeZero L] in
theorem tax_one (hw : 0 < w) (q : Site L) : 1 ≤ tax w q :=
  one_le_pow₀ ((le_div_iff₀ hw).mpr (by linarith only [height_nonneg q]))

omit [NeZero L] in
theorem prop_le (hσ : 0 < σ) (P v q : Site L) :
    propagator σ q (P-q) v ≤ 2*Trio.inverse (radius σ v) P q := by
  obtain ⟨h₁,_,h₃⟩ := lower σ q (P-q) v
  have hd := radius_pos hσ v
  have hh := (sq_pos_of_pos hd).trans_le h₁
  rw [propagator,Trio.inverse,←one_div,←div_eq_mul_inv,
    div_le_div_iff₀ hh (by positivity),one_mul]
  linarith only [h₁,h₃]

theorem row_le (hσ : 0 < σ) (w : ℝ) (P v : Site L) :
    row σ w P v ≤ Trio.pairSum (radius σ v) P +
      4*exchange (radius σ v) (radius σ v) P +
      4*tax w v*exchange (radius σ v) w P := by
  let d := radius σ v
  let U := Trio.inverse d P
  let F := fun q => Track.weight w q * U q
  have h (q : Site L) : meter σ w q (P-q) v ≤
      U q + 4*(Track.weight d q * U q) + 2*tax w v*(F q+F (P-q)) := by
    rw [meter,add_mul,one_mul]
    refine add_le_add (charge hσ ..) ((mul_le_mul_of_nonneg_left (prop_le hσ ..)
      (mul_nonneg (tax_nonneg w v) (add_nonneg (Track.weight_pos ..) (Track.weight_pos ..)))).trans_eq ?_)
    have hx : U (P-q) = U q := by
      unfold U Trio.inverse
      rw [sub_sub_cancel,add_right_comm]
    change _ * (2*U q) = _
    unfold F
    rw [hx]
    ring
  have hv := volume_pos L
  have he : ∑ q, F (P-q) = ∑ q, F q := Equiv.sum_comp (Equiv.subLeft P) F
  refine (div_le_div_of_nonneg_right (sum_le_sum fun q _ => h q) hv.le).trans_eq ?_
  simp only [sum_add_distrib,←mul_sum,he]
  change _ = (∑ q, U q)/𝑉 + 4*((∑ q, Track.weight d q*U q)/𝑉) +
    4*tax w v*((∑ q, F q)/𝑉)
  ring

end PairLog
end Moat
