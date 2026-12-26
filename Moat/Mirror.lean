module

public import Moat.LiftAdjoint

/-! # Nested colors with a nearly full independent channel
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Mirror
open Color
variable {X I : Type} [Fintype X] [Fintype I] [Nonempty I] {r s t : ℝ}


abbrev Space (I X : Type) := Option I × Bool × X

def bias (I : Type) [Fintype I] (r : ℝ) : Option I → X → ℂ
  | none, _ => (√r : ℂ)⁻¹
  | some _, _ => ↑(√((1-1/r)/(Fintype.card I : ℝ)))

def fee (I : Type) [Fintype I] (r : ℝ) := 2*((Fintype.card I:ℝ)/(1-1/r))

theorem slack (hr : 1 < r) : 0 < 1-1/r := sub_pos.mpr
  ((div_lt_one (zero_lt_one.trans hr)).mpr hr)

omit [Fintype X] in
theorem valid (I X : Type) [Fintype I] [Nonempty I] (hr : 1 < r) :
    Valid (bias (X:=X) I r) := by
  have hr' := zero_lt_one.trans hr
  have hs := slack hr
  have hi : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  intro x
  rw [Fintype.sum_option]
  simp only [bias,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    inv_pow,sq_sqrt hr'.le,sq_sqrt (div_pos hs hi).le,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

omit [Fintype X] in
theorem supports (hr : 1 < r) (i : Option I) (f : X → ℂ) : Supports (bias I r) i f := by
  have hr' := zero_lt_one.trans hr
  have hs := slack hr
  have hi : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  intro x _
  cases i <;> simp only [bias,ne_eq,inv_eq_zero,Complex.ofReal_eq_zero] <;> exact (by positivity : 0 < √_).ne'

def rows₂ (I : Type) [Fintype I] (r : ℝ) : (Bool × X) → Space I X → ℂ := Color.rows (bias I r)
def rows₁ (X : Type) := Color.rows (X:=X) (flat Bool)
def enter (I : Type) [Fintype I] (r : ℝ) := Lift.lift (rows₂ (X:=X) I r)
def exitMap (I : Type) [Fintype I] (r : ℝ) := Lift.lift (Lift.back (rows₂ (X:=X) I r))
def record (I : Type) [Fintype I] (r : ℝ) :=
  enter (X:=X) I r ∘ₗ Lift.lift (rows₁ X)

def privateMode (r : ℝ) (i : I) (f : X → ℂ) :=
  paint (bias I r) (some i) (paint (flat Bool) true f)

def freeMode (I : Type) [Fintype I] (r : ℝ) (f : X → ℂ) :=
  paint (bias I r) none (Lift.pull (Lift.back (rows₁ X)) f)

def residualMode (I : Type) [Fintype I] (r : ℝ) (f : X → ℂ) :=
  Lift.pull (Lift.back (rows₂ I r)) (paint (flat Bool) false f)

theorem ortho₂ (I X : Type) [Fintype X] [Fintype I] [Nonempty I] (hr : 1 < r) :
    Lift.Ortho (rows₂ (X:=X) I r) := ortho (valid I _ hr)

theorem ortho₁ (X : Type) [Fintype X] : Lift.Ortho (rows₁ X) := ortho (flat_valid Bool X)

theorem preserve (I : Type) [Fintype I] [Nonempty I] (hr : 1 < r) (v : Wave X) :
    ‖record I r v‖ = ‖v‖ := by
  rw [record,LinearMap.comp_apply,enter,Lift.isometry (ortho₂ I _ hr),Lift.isometry (ortho₁ X)]

theorem private_lower (hr : 1 < r) (i : I) (f : X → ℂ) (v : Wave X) :
    lower (privateMode r i f) (record I r v) = record I r (lower f v) := by
  simp only [record,LinearMap.comp_apply,privateMode,enter,rows₁,rows₂]
  rw [Lift.lift_lower,Color.restore (supports hr (some i) _),Lift.lift_lower,
    Color.restore (a:=flat Bool) (fun x _ => flat_pos Bool true x)]

theorem free_lower (I : Type) [Fintype I] [Nonempty I] (hr : 1 < r) (f : X → ℂ) (v : Wave X) :
    lower (freeMode I r f) (record I r v) = record I r (lower f v) := by
  simp only [record,LinearMap.comp_apply,freeMode,enter,rows₂]
  rw [Lift.lift_lower,Color.restore (supports hr none _),Lift.embed_lower (ortho₁ X)]

end Mirror
end Moat
