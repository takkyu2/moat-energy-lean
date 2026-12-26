module

public import Moat.SedgeResult
public import Moat.RowanCut

/-! # Rectangular coordinates for the extremely narrow low tips
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aster
open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.Axial Moat.Pane
variable {L N : ℕ} [NeZero L] {k z l q u v : Site L} {i j : ZMod L} {o : Bool}
    {e b θ t x y w a d r h D R : ℝ} {Z : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑲" => Site L
local notation "𝑱" => Axial.Label L
local notation "𝑽" => volume L
set_option maxHeartbeats 700000
set_option exponentiation.threshold 6000

def axis (e : ℝ) (o : Bool) (l : 𝑲) :=
  |c (turn o l).1| ≤ 50*e^2 ∧ |c (turn o l).2 - 1| ≤ 50*e^2

theorem dichotomy (hd : d ≤ e^2) (hl : l ∈ edges L (16*e^2) d) (o : Bool) :
    axis e o l ∨ axis e (!o) l := by
  have hh : |c l.1+c l.2-1| ≤ d := mem_shell.mp (edges_subset _ _ _ hl)
  have he : axis e false l ∨ axis e true l := by
    rcases mem_union.mp hl with hu|hu
    · have hc : |c l.1-0| ≤ 2*(16*e^2) := (mem_filter.mp hu).2
      left
      change |c l.1| ≤ 50*e^2 ∧ |c l.2-1| ≤ 50*e^2
      constructor <;> rw [abs_le] <;> constructor <;>
        linarith only [abs_le.mp hh,hd,abs_le.mp hc,sq_nonneg e]
    have hc : |c l.1-1| ≤ 2*(16*e^2) := (mem_filter.mp hu).2
    right
    change |c l.2| ≤ 50*e^2 ∧ |c l.1-1| ≤ 50*e^2
    constructor <;> rw [abs_le] <;> constructor <;>
      linarith only [abs_le.mp hh,hd,abs_le.mp hc,sq_nonneg e]
  cases o
  · exact he
  exact he.symm

omit [NeZero L] in
theorem tangent (he : 0 ≤ e) (hh : |c i - 1| ≤ 50*e^2) : |s i| ≤ 10*e := by
  nlinarith only [he,abs_nonneg (s i),sq_abs (s i),cs i,(abs_le.mp hh).1,sq_nonneg (c i-1)]

omit [NeZero L] in
theorem normal (hc : |c i| ≤ d) : 1 - |s i| ≤ d := by
  have h₁ := mul_le_mul_of_nonneg_right (s_range i) (abs_nonneg (s i))
  have h₂ := mul_le_mul_of_nonneg_right (c_range i) (abs_nonneg (c i))
  rw [←sq,sq_abs] at h₁ h₂
  linarith only [cs i,h₁,h₂,hc]

theorem normal_step (hc : |c i| ≤ d) (j : ZMod L) : abs (|c (i+j)| - |s j|) ≤ 2*d := by
  have ha : abs (|c (i+j)| - |-(s i*s j)|) ≤ d := by
    refine (abs_abs_sub_abs_le ..).trans ?_
    rw [c_sum,sub_neg_eq_add,sub_add_cancel,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (c_range _)).trans hc
  rw [abs_neg,abs_mul] at ha
  have hb := mul_le_of_le_one_left (abs_nonneg (s j)) (s_range i)
  have ht := mul_le_mul_of_nonneg_right (normal hc) (abs_nonneg (s j))
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha,hb,ht,
    mul_le_of_le_one_right ((abs_nonneg _).trans hc) (s_range j),(abs_nonneg _).trans hc]

omit [NeZero L] in
theorem axis_jac (hl : axis e (!o) l) : 1-50*e^2 ≤ jac o l := by
  have h₁ := normal hl.1
  cases o <;> change 1-50*e^2 ≤ _ <;> rw [sub_le_comm] <;> exact h₁

theorem step (l z : 𝑲) : gap (l+z) l ≤ 2*gap z 0 := by
  rw [add_comm]
  simpa only [zero_add] using gap_shift z 0 l

end Aster
end Moat
