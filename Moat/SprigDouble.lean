module

public import Moat.SprigBranch

/-! # The two-leg remainder after cancellation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sprig
open Moat.Graft Moat.Bath
variable {X : Type} [Fintype X] {V : Pair X} {T : Triple X}
    {B R : ℕ} [NeZero B] {x y : Site B} {t n a b d g h v : ℝ}


open Moat.Quartet
variable {m : X → ℂ} {f : Pair X} {U : Triple X} {H J E S D C : ℝ}

def edge (f : Pair X) (T : Triple X) (i : X) : Pair X :=
  fun j k => (f i j+f i k)*T i j k

theorem edge_le (ht : Sym3 T) (hs : ∀ j k, weight (T j k) ≤ J)
    (f : Pair X) (i : X) : square (edge f T i) ≤ 4*weight (f i)*J := by
  let y : Pair X := fun j k => f i j*T i j k
  have h₁ : square y ≤ weight (f i)*J := by
    unfold square y
    rw [weight,sum_mul]
    refine sum_le_sum fun j _ => ?_
    simp only [weight,norm_mul,mul_pow,←mul_sum]
    exact mul_le_mul_of_nonneg_left (hs i j) (sq_nonneg _)
  have h₂ (j k : X) : edge f T i j k = y j k + y k j := by
    rw [edge,add_mul,ht.1 i j k]
    simp only [y,ht.1 i j k]
  simp only [square,weight,h₂]
  refine (sum_le_sum fun j _ => sum_le_sum fun k _ => plus (y j k) (y k j)).trans ?_
  simp only [←mul_sum,sum_add_distrib]
  rw [show (∑ j, ∑ k, ‖y k j‖^2) = ∑ k, ∑ j, ‖y k j‖^2 from sum_comm]
  unfold square weight at h₁
  linarith only [h₁]

def stray (m : X → ℂ) (f : Pair X) (T : Triple X) (i : X) : Pair X :=
  fun j k => m j*(2*f j i+f j k)*T i i k

theorem stray_le (hm : ∀ i, ‖m i‖ = t) (hf : Sym f) (hw : ∀ i, weight (f i) ≤ S)
    (i : X) (T : Triple X) :
    square (stray m f T i) ≤ 10*t^2*S*weight (T i i) := by
  have h₀ (i : X) : ∑ j, ‖f j i‖^2 ≤ S := by
    simp_rw [show ∀ j, f j i = f i j from fun j => hf j i]
    exact hw i
  have h₁ (k : X) : (∑ j, ‖2*f j i+f j k‖^2) ≤ 10*S := by
    have h := sum_le_sum (s:=univ) fun j _ => plus (2*f j i) (f j k)
    simp only [norm_mul,Complex.norm_ofNat,mul_pow,←mul_sum,sum_add_distrib] at h
    linarith only [h,h₀ i,h₀ k]
  simp only [square,weight,stray,norm_mul,hm,mul_pow]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [←sum_mul,←mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₁ k)
    (sq_nonneg t)) (sq_nonneg _)).trans_eq (by ring)

end Sprig
end Moat
