module

public import Moat.SprigTimes

/-! # Uniform bound for a distinguished spectator leg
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

def outer (m : X → ℂ) (f : Pair X) (i : X) (V : Pair X) : Triple X :=
  fun j k l => m j*(f j i+f j k+f j l)*V k l

theorem outer_le (hm : ∀ i, ‖m i‖ = t) (hf : Sym f) (hw : ∀ i, weight (f i) ≤ S)
    (i : X) (V : Pair X) :
    cube (outer m f i V) ≤ 12*t^2*S*square V := by
  have h₀ (i : X) : ∑ j, ‖f j i‖^2 ≤ S := by
    simp_rw [show ∀ j, f j i = f i j from fun j => hf j i]
    exact hw i
  have h₁ (k l : X) : (∑ j, ‖f j i+f j k+f j l‖^2) ≤ 12*S := by
    have h := sum_le_sum (s:=univ) fun j _ => plus3 (f j i) (f j k) (f j l)
    simp only [←mul_sum,sum_add_distrib] at h
    linarith only [h,h₀ i,h₀ k,h₀ l]
  simp only [cube,square,weight,outer,norm_mul,hm,mul_pow]
  rw [sum_comm]
  simp only [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun l _ => ?_
  rw [←sum_mul,←mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₁ k l)
    (sq_nonneg t)) (sq_nonneg _)).trans_eq (by ring)

theorem size (hm : ∀ i, ‖m i‖ = t) (hf : Sym f) (hw : ∀ i, weight (f i) ≤ S)
    (ht : Sym3 T) (hs : ∀ i, square (T i) ≤ H) (i : X) :
    cube (four m f T i) ≤ 312*t^2*S*H := by
  have h₀ : 0 ≤ square (T i) := by unfold square weight;positivity
  have h₁ : 0 ≤ S := le_trans (by unfold weight; positivity) (hw i)
  have h₂ := h₀.trans (hs i)
  have he : branch m f T i = outer m f i (T i) := rfl
  rw [four,neg,he]
  refine (add _ _).trans ?_
  have h₃ := (rotate (outer m f i (T i))).trans
    (mul_le_mul_of_nonneg_left (outer_le hm hf hw _ _) (by norm_num))
  linarith only [h₃,attached hm ht hs f i,
    mul_le_mul_of_nonneg_left (hw i) (show 0 ≤ t^2*H by positivity),
    mul_le_mul_of_nonneg_left (hs i) (show 0 ≤ t^2*S by positivity)]

end Sprig
end Moat
