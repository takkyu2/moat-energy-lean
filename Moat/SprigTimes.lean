module

public import Moat.SprigNorm

/-! # Three weighted slices of a symmetric tensor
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

def point (w : X → ℂ) (T : Triple X) : Triple X := fun j k l => w j * T j k l

theorem point_bound (w : X → ℂ) (ht : ∀ i, square (T i) ≤ H) :
    cube (point w T) ≤ weight w * H := by
  unfold cube point
  rw [weight,sum_mul]
  refine sum_le_sum fun i _ => ?_
  simp only [square,weight,norm_mul,mul_pow,←mul_sum]
  exact mul_le_mul_of_nonneg_left (ht i) (sq_nonneg _)

theorem front (w : X → ℂ) (ht : Sym3 T) (hs : ∀ i, square (T i) ≤ H) :
    cube (fun j k l => (w j+w k+w l)*T j k l) ≤ 12*(weight w*H) := by
  have he : (fun j k l => (w j+w k+w l)*T j k l) = orbit (point w T) := by
    funext j k l
    simp only [orbit,point,ht.2 k j,ht.2 l j,ht.1 j l k]
    ring
  rw [he]
  exact (rotate _).trans (mul_le_mul_of_nonneg_left (point_bound w hs) (by norm_num))

def spray (w : X → ℂ) (V : Pair X) : Triple X := fun j k l => w j*V k l

theorem spray_sum (w : X → ℂ) (V : Pair X) :
    cube (spray w V) = weight w * square V := by
  simp only [cube,square,weight,spray,norm_mul,mul_pow,←mul_sum,←sum_mul]

theorem weight_mul (hm : ∀ i, ‖m i‖ = t) (w : X → ℂ) :
    weight (fun j => m j * w j) = t^2 * weight w := by
  simp only [weight,norm_mul,hm,mul_pow,mul_sum]

theorem attached (hm : ∀ i, ‖m i‖ = t) (ht : Sym3 T) (hs : ∀ i, square (T i) ≤ H)
    (f : Pair X) (i : X) : cube (row m f T i) ≤ 12*t^2*weight (f i)*H := by
  have he : row m f T i = m i • (fun j k l => (f i j+f i k+f i l)*T j k l) := by
    funext j k l
    simp only [row,Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [he,mul,hm]
  exact (mul_le_mul_of_nonneg_left (front _ ht hs) (sq_nonneg _)).trans_eq (by ring)

end Sprig
end Moat
