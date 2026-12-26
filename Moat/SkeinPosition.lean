module

public import Moat.SkeinMoments
public import Moat.CradleBound

/-! # Recenter the two created particles at the kinetic leg
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Skein

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

open Moat.LocalTest Moat.Aegis
variable {X : Type} [Fintype X] {A : Symbol L I}
    {U : Input L I (Wave X)} {H : Site L → X → ℂ}

variable {V W : Index L → Wave X} {r e : ℝ}

def center (d : ℝ) (x i : Site L) := Twill.weight d (i-x)

def two (V : Index L → Wave X) (x i l : Site L) := V (x,i-x,l-x)

def one (V : Index L → Wave X) (x i : Site L) := V (x,i-x,0)

theorem translate (G : Index L → ℝ) :
    (∑ x, ∑ i, ∑ l, G (x,i-x,l-x)) = ∑ j, G j := by
  rw [Fintype.sum_prod_type (α₁:=Site L)]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type (α₁:=Site L)]
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun i => ?_
  simp only [Equiv.subRight_apply]
  exact Equiv.sum_comp (Equiv.subRight x) (fun l => G (x,i-x,l))

theorem face (G : Index L → ℝ) (hg : ∀ j, 0 ≤ G j) :
    (∑ x, ∑ i, G (x,i-x,0)) ≤ ∑ j, G j := by
  rw [Fintype.sum_prod_type (α₁:=Site L)]
  refine sum_le_sum fun x _ => ?_
  rw [Fintype.sum_prod_type (α₁:=Site L)]
  have he := Equiv.sum_comp (Equiv.subRight x) (fun i => G (x,i,0))
  refine he.trans_le (sum_le_sum fun i _ => ?_)
  exact single_le_sum (f:=fun l => G (x,i,l)) (fun l _ => hg _) (mem_univ _)

theorem two_mass (V : Index L → Wave X) :
    (∑ x, Cradle.mass (two V x)) = ∑ j, ‖V j‖^2 :=
  translate fun j => ‖V j‖^2

theorem one_mass (V : Index L → Wave X) :
    (∑ x, Cradle.size (one V x)) ≤ ∑ j, ‖V j‖^2 :=
  face (fun j => ‖V j‖^2) (fun _ => sq_nonneg _)

theorem front (d : ℝ) (V : Index L → Wave X) :
    (∑ x, Cradle.front (center d x) (two V x)) = ∑ j, burden d j*‖V j‖^2 :=
  translate fun j => burden d j*‖V j‖^2

theorem ones (hd : 0 < d) (H : Site L → X → ℂ) (V : Index L → Wave X) :
    (∑ x, Cradle.net (center d x) (Cradle.drift H (one V x))) ≤
      ∑ j, burden d j*localMass (crop d j.1 H) (V j) := by
  refine le_trans ?_ (face _ (fun j => mul_nonneg
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mass_nonneg ..)))
  refine sum_le_sum fun x _ => sum_le_sum fun i _ => ?_
  change (∑ k, (Twill.weight d (i-x)/Twill.weight d (k-x))*‖lower (H k) (V (x,i-x,0))‖^2) ≤
    (Twill.weight d (i-x)*Twill.weight d (0:Site L))*localMass (crop d x H) (V (x,i-x,0))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (sq_nonneg _) (weight_min hd (0:Site L))) (mass_nonneg ..))
  simp only [mass_crop,mask,div_eq_mul_inv,mul_assoc,mul_sum,le_refl]

end Skein
end Moat
