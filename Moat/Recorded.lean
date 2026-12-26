module

public import Moat.Sample

/-! # A local record from an axis mode and a separated remote mode
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Record
open Moat.Dual Moat.LocalTest

variable {X : Type} [Fintype X] {f g z : X → ℂ} {a b : ℝ}


def pop (f : X → ℂ) := (raise f) ∘ₗ (lower f)
def pairList (f g : X → ℂ) (i : Bool) := if i then f else g
def total (f g : X → ℂ) (a : ℝ) := denominator (pairList f g) a
def rest (g : X → ℂ) (a : ℝ) := denominator (fun _ : Unit => g) a
def inverse (f g : X → ℂ) {a : ℝ} (ha : 0 < a) := resolve (pairList f g) ha

theorem pop_value (f : X → ℂ) (φ : Wave X) : pop f φ = raise f (lower f φ) := rfl

theorem pop_sym (f : X → ℂ) (φ ψ : Wave X) : ⟪pop f φ,ψ⟫_ℂ = ⟪φ,pop f ψ⟫_ℂ :=
  (raise_adj ..).trans (lower_adj ..)

theorem pop_pos (f : X → ℂ) (φ : Wave X) : (⟪φ,pop f φ⟫_ℂ).re = ‖lower f φ‖^2 := by
  rw [pop_value,←lower_adj,inner_norm_sq]

theorem pop_lower (ho : overlap f g = 0) (φ : Wave X) :
    lower f (pop g φ) = pop g (lower f φ) := by
  simp only [pop_value,lower_raise,ho,zero_smul,add_zero,lower_comm f g]

theorem orth_rev (ho : overlap f g = 0) : overlap g f = 0 :=
  norm_eq_zero.mp ((Dual.swap ..).trans (norm_eq_zero.mpr ho))

theorem pop_inner (ho : overlap f g = 0) (φ ψ : Wave X) :
    ⟪pop f φ,pop g ψ⟫_ℂ = ⟪lower g (lower f φ),lower g (lower f ψ)⟫_ℂ := by
  rw [pop_value f,raise_adj,pop_lower ho,pop_value,←lower_adj]

theorem pop_comm (ho : overlap f g = 0) (φ : Wave X) :
    pop f (pop g φ) = pop g (pop f φ) := by
  have he (ψ : Wave X) : ⟪pop f (pop g φ), ψ⟫_ℂ = ⟪pop g (pop f φ), ψ⟫_ℂ := by
    rw [pop_sym,pop_sym g (pop f φ),pop_inner (orth_rev ho),pop_inner ho,lower_comm g f,lower_comm g f]
  have hn : ‖pop f (pop g φ) - pop g (pop f φ)‖^2 = 0 := by
    rw [←inner_norm_sq,inner_sub_left,he,sub_self,Complex.zero_re]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))

theorem rest_value (g : X → ℂ) (a : ℝ) (φ : Wave X) :
    rest g a φ = (a:ℂ) • φ + pop g φ := by
  rw [rest,denom_apply,occ_apply,Fintype.sum_unique]
  rfl

theorem total_value (f g : X → ℂ) (a : ℝ) (φ : Wave X) :
    total f g a φ = pop f φ + rest g a φ := by
  simp only [total,denom_apply,occ_apply,Fintype.sum_bool,pairList,ite_true,Bool.false_eq_true,
    ite_false,rest_value,pop_value]
  abel

theorem cancel (f g : X → ℂ) (ha : 0 < a) (ψ : Wave X) :
    total f g a (inverse f g ha ψ) = ψ := solution ..

theorem rest_sym (g : X → ℂ) (a : ℝ) (φ ψ : Wave X) : ⟪rest g a φ,ψ⟫_ℂ = ⟪φ,rest g a ψ⟫_ℂ := by
  rw [rest_value,rest_value,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,pop_sym]

theorem total_sym (f g : X → ℂ) (a : ℝ) (φ ψ : Wave X) :
    ⟪total f g a φ,ψ⟫_ℂ = ⟪φ,total f g a ψ⟫_ℂ := by
  rw [total_value,total_value,inner_add_left,inner_add_right,pop_sym,rest_sym]

theorem total_comm (ho : overlap f g = 0) (a : ℝ) (φ : Wave X) :
    rest g a (total f g a φ) = total f g a (rest g a φ) := by
  have he : rest g a (pop f φ) = pop f (rest g a φ) := by
    rw [rest_value,rest_value,map_add,map_smul,pop_comm ho]
  rw [total_value,map_add,he,total_value]

theorem total_pos (f g : X → ℂ) (ha : 0 < a) (ψ : Wave X) :
    0 ≤ (⟪ψ,total f g a ψ⟫_ℂ).re := by
  rw [total,denom_re]
  exact add_nonneg (by positivity) (mass_nonneg ..)

theorem total_square (ho : overlap f g = 0) (a : ℝ) (ψ : Wave X) :
    ‖total f g a ψ‖^2 = a^2*‖ψ‖^2 + 2*a*(‖lower f ψ‖^2+‖lower g ψ‖^2) +
      (‖pop f ψ‖^2+2*‖lower g (lower f ψ)‖^2+‖pop g ψ‖^2) := by
  rw [total,denom_square,occ_apply,localMass,Fintype.sum_bool,Fintype.sum_bool]
  change _ + _ + ‖pop f ψ + pop g ψ‖^2 = _
  rw [norm_add_sq (𝕜:=ℂ),pop_inner ho]
  exact congrArg (fun y : ℝ => a^2*‖ψ‖^2 + 2*a*(‖lower f ψ‖^2+‖lower g ψ‖^2) +
    (‖pop f ψ‖^2+2*y+‖pop g ψ‖^2)) (inner_norm_sq _)

theorem total_budget (ho : overlap f g = 0) (ha : 0 < a) (ψ : Wave X) :
    ‖pop f ψ‖^2 + ‖lower g (lower f ψ)‖^2 + a*‖lower f ψ‖^2 ≤ ‖total f g a ψ‖^2 := by
  rw [total_square ho]
  linarith only [sq_nonneg ‖pop g ψ‖,sq_nonneg ‖lower g (lower f ψ)‖,mul_nonneg ha.le
    (sq_nonneg ‖lower f ψ‖),mul_nonneg ha.le (sq_nonneg ‖lower g ψ‖),
    mul_nonneg (sq_nonneg a) (sq_nonneg ‖ψ‖)]

theorem inverse_free (ha : 0 < a) (hz : overlap z f = 0) (hz' : overlap z g = 0) (ψ : Wave X) :
    lower z (inverse f g ha ψ) = inverse f g ha (lower z ψ) := by
  apply resolve_comm
  intro i
  cases i
  · exact hz'
  exact hz

end Record
end Moat
