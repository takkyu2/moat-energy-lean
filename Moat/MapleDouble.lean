module

public import Moat.MapleFrames
public import Moat.MaplePass

/-! # Transferring the two-index angular window past the smoothed seed
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Maple
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {x y z u i j k l p q : Site L}
    {r t s α A B C d a b : ℝ} {Z Y W : Finset (Site L)} {f g σ : Site L → ℝ}
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
local notation "𝑉" => volume L
local notation "𝑷" => Pane.kernel
local notation "𝒲" => Axial.window

open Moat.Sieve
variable {T : Site L → E →ₗ[ℂ] F}
local notation "ℱ" => Screen.χ W s
local notation "ℳ" => (10^19*(s/r))

omit [InnerProductSpace ℂ E] in
theorem split (a b c : E) : ‖a-c‖^2 ≤ 2*(‖a-b‖^2 + ‖b-c‖^2) := by
  have ht := norm_add_le (a-b) (b-c)
  rw [sub_add_sub_cancel] at ht
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  linarith only [sq_nonneg (‖a-b‖-‖b-c‖)]

theorem twice (h : Frame r Z) (hw : Admissible s W) (hs : 0 < s)
    (hT : ∀ z v, ‖T z v‖ ≤ ‖v‖) (v : Site L → E) :
    ∑ j, ∑ x, ‖smear ℱ T x (Sieve.smooth (Axial.pair Z j) v x) -
      Sieve.smooth (Axial.pair Z j) (fun y => smear ℱ T y (v y)) x‖^2 ≤
    4*ℳ*(∑ y, ‖v y‖^2) := by
  let U := smear ℱ T
  let g := fun y => U y (v y)
  let f := fun j => Sieve.smooth (entry Z j) v
  let u := fun j y => U y (f j y)
  let w := fun j => Sieve.smooth (entry Z j) g
  have h₁ := sum_le_sum (s:=univ) (fun j _ => pass h hw hs hT (f j))
  have he : (∑ j, ∑ y, ‖f j y‖^2) = ∑ y, ‖v y‖^2 := tight h v
  rw [←mul_sum,he] at h₁
  have h₂ : ∑ j, ∑ i, ∑ x, ‖Sieve.smooth (entry Z i) (u j) x -
      Sieve.smooth (entry Z i) (w j) x‖^2 ≤ ℳ*∑ y, ‖v y‖^2 := by
    simp_rw [second h]
    exact pass h hw hs hT v
  rw [Fintype.sum_prod_type,sum_comm]
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by norm_num : (0:ℝ) ≤ 2)) (le_of_eq (by ring)))
  rw [←sum_add_distrib,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [←sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [←sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h₃ (v₀ : Site L → E) : Sieve.smooth (Axial.pair Z (i,j)) v₀ =
      Sieve.smooth (entry Z i) (Sieve.smooth (entry Z j) v₀) := compose ..
  have h₄ (v₀ : Site L → F) : Sieve.smooth (Axial.pair Z (i,j)) v₀ =
      Sieve.smooth (entry Z i) (Sieve.smooth (entry Z j) v₀) := compose ..
  rw [h₃,h₄]
  exact split _ _ _

end Maple
end Moat
