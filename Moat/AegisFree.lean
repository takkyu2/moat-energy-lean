module

public import Moat.AegisEcho

/-! # The free spatial channel using the two independent branches of the mirror
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aegis

open Moat.Spectral Moat.Mirror Moat.Guard
variable {L : ℕ} [NeZero L] {X I : Type} [Fintype X] [Fintype I]
    {S : Finset (Site L)} {a b r : ℝ}

open Moat.Color
variable [Nonempty I] {i j l : I}

def branch (I : Type) [Fintype I] (r : ℝ) (b : Bool) (f : X → ℂ) :=
  paint (bias I r) none (paint (flat Bool) b f)

def main (I : Type) [Fintype I] (r : ℝ) (S : Finset (Site L)) :=
  echo (branch I r true) (branch I r false) S

theorem direct (I : Type) [Fintype I] [Nonempty I] (hr : 1 < r) (b : Bool)
    (f : X → ℂ) (v : Wave X) :
    lower (branch I r b f) (record I r v) = record I r (lower f v) := by
  simp only [record,LinearMap.comp_apply,branch,enter,rows₁,rows₂]
  rw [Lift.lift_lower,Color.restore (supports hr none _),Lift.lift_lower,
    Color.restore (a:=flat Bool) (fun x _ => flat_pos Bool b x)]

theorem branch_gram (I : Type) [Fintype I] (hr : 1 < r) (b : Bool) (f g : X → ℂ) :
    overlap (branch I r b f) (branch I r b g) = (2*r:ℂ)*overlap f g := by
  rw [branch,branch,Color.same]
  simp only [bias,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    ←Complex.ofReal_pow,inv_pow,sq_sqrt (zero_lt_one.trans hr).le,←sum_div]
  rw [←overlap,flat_same,Fintype.card_bool]
  push_cast
  rw [div_inv_eq_mul]
  ring

theorem branches (I : Type) [Fintype I] (r : ℝ) (f g : X → ℂ) :
    overlap (branch I r true f) (branch I r false g) = 0 := by
  rw [branch,branch,Color.same]
  simp only [bias,←sum_div]
  rw [←overlap,Color.different _ (by decide : true ≠ false),zero_div]

theorem main_gram (I : Type) [Fintype I] (hr : 1 < r) (S : Finset (Site L)) :
    Cradle.Canon (main I r S) r :=
  echo_gram (branch_gram I hr true) (branch_gram I hr false) (branches I r) S

theorem main_lower (I : Type) [Fintype I] [Nonempty I] (hr : 1 < r)
    (S : Finset (Site L)) (x : Site L) (ψ : Wave (Site L)) :
    lower (main I r S x) (record I r ψ) = record I r (lower (packet (high S) x) ψ) :=
  echo_lower (record I r) ψ (fun f => direct I hr true f ψ)
    (fun f => direct I hr false f ψ) S x

omit [Nonempty I] in
theorem main_outside (r : ℝ) (S : Finset (Site L)) (x : Site L) :
    Outside r (main I r S x) := by
  intro i f
  rw [main,echo,half_overlap,branch,branch,privateMode,
    Color.different _ (by simp : (none : Option I) ≠ some i),
    Color.different _ (by simp : (none : Option I) ≠ some i),add_zero,mul_zero]

theorem main_mass (I : Type) [Fintype I] [Nonempty I] (hr : 1 < r)
    (S : Finset (Site L)) (ψ : Wave (Site L)) :
    (∑ x, ‖lower (main I r S x) (record I r ψ)‖^2) = Spectral.occ ψ (univ \ S) := by
  simp only [main_lower I hr,preserve I hr,high_mass]

end Aegis
end Moat
