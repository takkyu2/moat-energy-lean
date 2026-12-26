module

public import Moat.AsterResult

/-! # The displacement set is a normal strip and a distant transverse strip
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dahlia
open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.Pane
variable {L N : ℕ} [NeZero L] {k z l q u v : Site L} {i j : ZMod L} {o : Bool}
    {e b θ t x y w a d r h D R : ℝ} {Z : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑲" => Site L
local notation "𝑱" => Axial.Label L
local notation "𝑽" => volume L
set_option maxHeartbeats 700000
set_option exponentiation.threshold 6000

variable {S : Finset (Site L)} {α σ C : ℝ}
open Moat.Aster

def live (S : Finset 𝑲) (b θ : ℝ) (o : Bool) (z : 𝑲) :=
  ∃ l ∈ S, Aster.mask b θ o (l+z) ≠ 0

def region (b θ : ℝ) (o : Bool) (z : 𝑲) :=
  |s (turn o z).1| ≤ 4*b ∨ |c (turn o z).1| ≤ 4*θ

theorem silent (hz : ¬live S b θ o z) (Z : Finset 𝑲) :
    Aster.take S Z b θ o z = 0 := by
  funext j l
  by_cases hl : l ∈ S
  · have hm : Aster.mask b θ o (l+z) = 0 := by_contra fun h => hz ⟨l,hl,h⟩
    simp [Aster.take,Linen.take,Aster.window,Axial.list,hm]
  exact Aster.take_out hl _ _ _ _ _ j

omit [NeZero L] in
theorem opposite (hl : Aster.axis e (!o) l) : |c (turn o l).1-1| ≤ 50*e^2 := by
  cases o <;> exact hl.2

theorem slide (i j : ZMod L) : |c (i+j)-c j| ≤ |c i-1|+|s i| := by
  rw [c_sum,show c i*c j - s i*s j-c j=(c i-1)*c j-s i*s j by ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (c_range _))
    (mul_le_of_le_one_right (abs_nonneg _) (s_range _))

theorem cover (hb : 0 < b) (hb' : b ≤ θ) (he : 0 ≤ e)
    (he' : 50*e^2 ≤ b) (ht : 10*e ≤ θ) (hd : d ≤ e^2)
    (hz : live (edges L (16*e^2) d) b θ o z) :
    region b θ o z := by
  obtain ⟨l,hl,hm⟩ := hz
  have hu := (active hb (hb.trans_le hb') hm).1
  rw [turn_add,Prod.fst_add] at hu
  rcases dichotomy hd hl o with hh|hh
  · left
    linarith only [hu,he',abs_le.mp (normal_step hh.1 (turn o z).1)]
  right
  have hh' := opposite hh
  have hv := slide (turn o l).1 (turn o z).1
  linarith only [hh',tangent he hh',hv,ht,he',hb',hu,
    abs_sub_abs_le_abs_sub (c (turn o z).1) (c ((turn o l).1+(turn o z).1)),
    abs_sub_comm (c (turn o z).1) (c ((turn o l).1+(turn o z).1))]

theorem low_jac (he : 0 ≤ e) (hd : d ≤ e^2) (hl : l ∈ edges L (16*e^2) d) :
    ∃ i, jac i l ≤ 10*e := by
  rcases dichotomy hd hl false with hh|hh
  · exact ⟨false,tangent he hh.2⟩
  exact ⟨true,tangent he hh.2⟩

end Dahlia
end Moat
