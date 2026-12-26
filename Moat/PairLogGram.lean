module

public import Moat.PairLogArc

/-! # Exchange of a distinguished leg in a three-term sum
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

variable {E : Type*} [NormedAddCommGroup E] {U : Site L → Site L → E}
    {F : Site L → Site L → Site L → E}

omit [NeZero L] in
theorem dual (hw : 0 < w) (q : Site L) : tax w q * Track.weight w q = 1 := by
  have := height_nonneg q
  unfold tax Track.weight
  field_simp

omit [NeZero L] in
theorem cross (hw : 0 < w) (v k : Site L) (x y : ℝ) :
    2*x*y ≤ tax w v * Track.weight w k*x^2 + tax w k*Track.weight w v*y^2 := by
  let a := tax w v * Track.weight w k
  let b := tax w k * Track.weight w v
  have hh : a*b = 1 := by
    unfold a b
    rw [mul_mul_mul_comm,mul_comm (Track.weight w k),mul_mul_mul_comm,
      dual hw,dual hw,one_mul]
  have hp : 0 < a := lt_of_le_of_ne (mul_nonneg (tax_nonneg ..) (Track.weight_pos ..))
    (fun h => by rw [←h,zero_mul] at hh;exact zero_ne_one hh)
  change _ ≤ a*x^2+b*y^2
  apply le_of_mul_le_mul_left _ hp
  linarith only [sq_nonneg (a*x-y),congrArg (· * y^2) hh]

omit [NeZero L] in
theorem cycle (hw : 0 < w) (σ : ℝ) (k l v : Site L) (x y z : E) :
    ‖x+y+z‖^2*propagator σ k l v ≤ ‖x‖^2*meter σ w k l v +
      ‖y‖^2*meter σ w l v k + ‖z‖^2*meter σ w v k l := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (x+y) z).trans
    (add_le_add (norm_add_le x y) le_rfl)) 2
  have hs (q r t : Site L) : propagator σ r t q = propagator σ q r t := by
    unfold propagator sumSq
    rw [add_comm _ (height q^2),←add_assoc]
  have hg : 0 ≤ propagator σ k l v := by unfold propagator sumSq;positivity
  rw [meter,meter,meter,hs l v k,hs k l v]
  simp only [←mul_assoc,←add_mul]
  refine mul_le_mul_of_nonneg_right (hh.trans ?_) hg
  linarith only [cross hw v k ‖x‖ ‖y‖,cross hw v l ‖x‖ ‖z‖,cross hw k l ‖y‖ ‖z‖]

end PairLog
end Moat
