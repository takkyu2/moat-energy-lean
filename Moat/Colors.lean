module

public import Moat.Lift

/-! # Independent auxiliary colors with exact annihilation and commutator factors
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Color
variable {X I : Type} [Fintype X] [Fintype I]

def rows (a : I → X → ℂ) (x : X) (i : I × X) : ℂ := if i.2 = x then a i.1 x else 0

def split (a : I → X → ℂ) := Lift.lift (rows a)

/-- The left inverse is used only where the corresponding coefficient is nonzero. -/
def paint (a : I → X → ℂ) (i : I) (f : X → ℂ) (p : I × X) : ℂ :=
  if p.1 = i then f p.2 / conj (a i p.2) else 0

def Valid (a : I → X → ℂ) : Prop := ∀ x, ∑ i, ‖a i x‖^2 = 1

def Supports (a : I → X → ℂ) (i : I) (f : X → ℂ) : Prop :=
  ∀ x, f x ≠ 0 → a i x ≠ 0

variable {a : I → X → ℂ}

theorem ortho (h : Valid a) : Lift.Ortho (rows a) := by
  intro x y
  by_cases hx : x = y
  · subst y
    rw [overlap_self]
    have hw : weight (rows a x) = 1 := by
      unfold weight
      simpa [Fintype.sum_prod_type,rows,apply_ite] using (h x)
    simp [hw]
  · simp [overlap,Fintype.sum_prod_type,rows,hx]

theorem split_norm (h : Valid a) (ψ : Wave X) : ‖split a ψ‖ = ‖ψ‖ :=
  Lift.isometry (ortho h) ψ

theorem split_fixed (a : I → X → ℂ) {N : ℕ} {ψ : Wave X} (h : Fixed N ψ) :
    Fixed N (split a ψ) := by
  rw [split,Lift.lift_fixed _ h]
  exact Lift.fixed _ _ _

theorem restore {i : I} {f : X → ℂ} (h : Supports a i f) :
    Lift.pull (rows a) (paint a i f) = f := by
  ext1 x
  by_cases hx : f x = 0
  · simp [Lift.pull,overlap,Fintype.sum_prod_type,paint,rows,apply_ite,hx]
  · simp [Lift.pull,overlap,Fintype.sum_prod_type,paint,rows,apply_ite,h x hx]

theorem erase {i : I} {f : X → ℂ} (h : Supports a i f) (ψ : Wave X) :
    lower (paint a i f) (split a ψ) = split a (lower f ψ) := by
  rw [split,Lift.lift_lower,restore h]

theorem different (a : I → X → ℂ) {i j : I} (h : i ≠ j) (f g : X → ℂ) :
    overlap (paint a i f) (paint a j g) = 0 := by
  unfold overlap
  refine sum_eq_zero fun p _ => ?_
  by_cases hp : p.1 = i <;> simp [paint,hp,h]

theorem commute (a : I → X → ℂ) {i j : I} (h : i ≠ j) (f g : X → ℂ)
    (φ : Wave (I × X)) :
    lower (paint a i f) (raise (paint a j g) φ) =
    raise (paint a j g) (lower (paint a i f) φ) := by
  rw [lower_raise,different a h,zero_smul,add_zero]

theorem same (a : I → X → ℂ) (i : I) (f g : X → ℂ) :
    overlap (paint a i f) (paint a i g) = ∑ x, (f x * conj (g x)) / (‖a i x‖:ℂ)^2 := by
  simp only [overlap,Fintype.sum_prod_type_right]
  refine sum_congr rfl fun x _ => ?_
  simp [paint,div_mul_div_comm,←Complex.ofReal_pow,←Complex.normSq_eq_norm_sq,
    ←Complex.mul_conj,mul_comm]

section Equal
variable (I : Type) [Fintype I] [Nonempty I]

def flat (_i : I) (_ : X) : ℂ := ((√(Fintype.card I) : ℝ) : ℂ)⁻¹

omit [Fintype X] in
theorem flat_pos (i : I) (x : X) : flat I i x ≠ 0 := by
  have := Fintype.card_pos (α := I)
  simp [flat,this.ne']

theorem flat_valid (X : Type) : Valid (flat (X := X) I) := by
  have hc := Fintype.card_pos (α := I)
  intro x
  simp [flat,inv_pow,sq_sqrt,ne_of_gt hc]

omit [Nonempty I] in
theorem flat_same (i : I) (f g : X → ℂ) :
    overlap (paint (flat I) i f) (paint (flat I) i g) = Fintype.card I * overlap f g := by
  rw [same,overlap,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp [flat,←Complex.ofReal_pow,inv_pow,sq_sqrt,mul_comm]

theorem flat_erase (i : I) (f : X → ℂ) (ψ : Wave X) :
    lower (paint (flat I) i f) (split (flat I) ψ) = split (flat I) (lower f ψ) :=
  erase (fun x _ => flat_pos I i x) ψ

end Equal
end Color
end Moat
