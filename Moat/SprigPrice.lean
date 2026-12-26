module

public import Moat.SprigDouble

/-! # Price of the residual contact after the quartic correction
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

theorem contact (hm : ∀ i, ‖m i‖ = t) (hf : Sym f) (hu : ∀ i, f i i = 1)
    (hw : ∀ i, weight (f i) ≤ S) (ht : Sym3 T) (hs : ∀ j k, weight (T j k) ≤ J)
    (i : X) : square (four m f T i i + (2*m i) • T i) ≤ 144*t^2*S*J := by
  have hp : 0 ≤ S := le_trans (by unfold weight;positivity) (hw i)
  have hq : 0 ≤ J := le_trans (by unfold weight;positivity) (hs i i)
  have he := (edge_le ht hs f i).trans (show 4*weight (f i)*J ≤ 4*S*J by gcongr;exact hw i)
  have hv := (stray_le hm hf hw i T).trans
    (mul_le_mul_of_nonneg_left (hs i i) (by positivity))
  let Z := stray m f T i
  have eq (j k : X) : ‖(four m f T i i + (2*m i) • T i) j k‖^2 ≤
      4*(‖Z j k‖^2+‖Z k j‖^2+((2*t)^2*‖edge f T i j k‖^2)) := by
    rw [cancel m hu,norm_neg,add_comm]
    simpa only [Z,stray,edge,norm_mul,hm,Complex.norm_ofNat,mul_pow,mul_assoc] using
      plus3 (Z j k) (Z k j) (2*m i*edge f T i j k)
  unfold square weight
  refine (sum_le_sum fun j _ => sum_le_sum fun k _ => eq j k).trans ?_
  simp only [←mul_sum,sum_add_distrib]
  rw [show (∑ j, ∑ k, ‖Z k j‖^2) = ∑ k, ∑ j, ‖Z k j‖^2 from sum_comm]
  change square Z ≤ _ at hv
  have hz := mul_le_mul_of_nonneg_left he (sq_nonneg t)
  unfold square weight at hv hz
  linarith only [hv,hz]

end Sprig
end Moat
