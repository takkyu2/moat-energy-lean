module

public import Moat.Mirror

/-! # Exact commutators in the free channel and both spare-mode orthogonalities
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Mirror
open Color
variable {X I : Type} [Fintype X] [Fintype I] [Nonempty I] {r s t : ℝ}


theorem private_gram (hr : 1 < r) (i : I) (f g : X → ℂ) :
    overlap (privateMode r i f) (privateMode r i g) = fee I r * overlap f g := by
  have hs := slack hr
  have hi : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [privateMode,privateMode,Color.same]
  simp only [bias,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    ←Complex.ofReal_pow,sq_sqrt (div_pos hs hi).le,← sum_div]
  rw [← overlap,flat_same,Fintype.card_bool,fee]
  push_cast
  rw [div_div_eq_mul_div]
  ring

theorem free_gram (I : Type) [Fintype I] (hr : 1 < r) (f g : X → ℂ) :
    overlap (freeMode I r f) (freeMode I r g) = r * overlap f g := by
  rw [freeMode,freeMode,Color.same]
  simp only [bias,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    ←Complex.ofReal_pow,inv_pow,sq_sqrt (zero_lt_one.trans hr).le,← sum_div]
  rw [←overlap,Lift.pull_back,Lift.roundtrip (ortho₁ X),Complex.ofReal_inv,div_inv_eq_mul,mul_comm]

omit [Nonempty I] in
theorem separate {i j : I} (h : i ≠ j) (r : ℝ) (f g : X → ℂ) :
    overlap (privateMode r i f) (privateMode r j g) = 0 :=
  different _ (fun he => h (Option.some.inj he)) _ _

omit [Nonempty I] in
theorem free_apart (r : ℝ) (i : I) (f g : X → ℂ) :
    overlap (freeMode I r f) (privateMode r i g) = 0 :=
  different _ (by simp : (none : Option I) ≠ some i) _ _

theorem residual_apart (hr : 1 < r) (i : I) (f g : X → ℂ) :
    overlap (residualMode I r f) (privateMode r i g) = 0 := by
  rw [residualMode,privateMode,Lift.pull_back,rows₂,Color.restore (supports hr _ _)]
  exact different _ (by decide : false ≠ true) _ _

theorem fee_pos (I : Type) [Fintype I] [Nonempty I] (hr : 1 < r) : 0 < fee I r := by
  have := Fintype.card_pos (α:=I)
  exact mul_pos (by norm_num) (div_pos (by positivity) (slack hr))

theorem private_weight (hr : 1 < r) (i : I) (f : X → ℂ) :
    weight (privateMode r i f) = fee I r * weight f := by
  have he := private_gram hr i f f
  rw [overlap_self,overlap_self] at he
  exact_mod_cast he

theorem free_weight (I : Type) [Fintype I] (hr : 1 < r) (f : X → ℂ) :
    weight (freeMode I r f) = r * weight f := by
  have he := free_gram I hr f f
  rw [overlap_self,overlap_self] at he
  exact_mod_cast he

end Mirror
end Moat
