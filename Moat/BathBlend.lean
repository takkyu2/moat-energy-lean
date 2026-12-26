module

public import Moat.BathLimit
public import Moat.BathLinear

/-! # Mixing a linear system with its coherent source
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bath
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
    {L N M : ℕ} [NeZero L] {u : Repulsion} {n μ U : ℝ}
    {ψ φ : Wave (Site L)}


variable {f : X → Y → ℂ} {s c : ℝ} {m t : X → ℂ}

def blend (f : X → Y → ℂ) (c s : ℝ) (x : X) : Y ⊕ X → ℂ :=
  Sum.elim ((c:ℂ) • f x) ((s:ℂ) • row x)

theorem blend_ortho (hf : Lift.Ortho f) (hcs : c^2+s^2=1) :
    Lift.Ortho (blend f c s) := by
  intro x y
  rw [overlap,Fintype.sum_sum_type]
  have hr : overlap (row x) (row y) = if x = y then 1 else 0 := by
    rw [row_right,row,eq_comm (a:=y) (b:=x)]
  have hw {Z : Type} [Fintype Z] (u v : Z → ℂ) (a : ℝ) :
      overlap ((a:ℂ) • u) ((a:ℂ) • v) = (a:ℂ)^2 * overlap u v := by
    simp only [overlap,Pi.smul_apply,smul_eq_mul,map_mul,Complex.conj_ofReal,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  change overlap ((c:ℂ) • f x) ((c:ℂ) • f y) +
    overlap ((s:ℂ) • row x) ((s:ℂ) • row y) = _
  rw [hw,hw,hf x y,hr,←add_mul,show (c:ℂ)^2+(s:ℂ)^2=1 by exact_mod_cast hcs,one_mul]

def base (f : X → Y → ℂ) (c : ℝ) (x : X) := (c:ℂ) • lower (f x)
def shift (a : X → Module.End ℂ (Wave Y)) (m : X → ℂ) (x : X) :=
  a x + m x • (1 : Module.End ℂ (Wave Y))

omit [Fintype X] [Fintype Y] in
theorem shift_apply (a : X → Module.End ℂ (Wave Y)) (m : X → ℂ) (x : X) (χ : Wave Y) :
    shift a m x χ = a x χ + m x • χ := rfl

theorem blend_apply (f : X → Y → ℂ) (c s : ℝ) (x : X) (χ : Wave Y) (ξ : Wave X) :
    lower (blend f c s x) (tensor χ ξ) =
      tensor (base f c x χ) ξ + tensor χ ((s:ℂ) • ann x ξ) := by
  rw [lower_apply,Fintype.sum_sum_type,←row_lower,base,LinearMap.smul_apply,lower_apply,lower_apply]
  simp only [blend,Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,ann_left,ann_right,
    map_smul,map_sum,LinearMap.sum_apply,LinearMap.smul_apply,smul_sum,smul_smul]

theorem blend_pulse (f : X → Y → ℂ) (c : ℝ) (x : X) (χ : Wave Y)
    (hm : ∀ i, (s:ℂ)*t i = m i) (n : ℕ) :
    lower (blend f c s x) (tensor χ (pulse t (n+1))) =
      tensor (base f c x χ) (pulse t (n+1)) + tensor (m x • χ) (pulse t n) := by
  rw [blend_apply,pulse_ann,smul_smul,hm,map_smul,map_smul,LinearMap.smul_apply]

theorem twice (f : X → Y → ℂ) (c : ℝ) (x : X) (χ : Wave Y)
    (hm : ∀ i, (s:ℂ)*t i = m i) (n : ℕ) :
    lower (blend f c s x) (lower (blend f c s x) (tensor χ (pulse t (n+2)))) =
      layers t n (base f c x (base f c x χ))
        (m x • base f c x χ + m x • base f c x χ) (m x • m x • χ) := by
  rw [blend_pulse _ _ _ _ hm (n+1),map_add,blend_pulse _ _ _ _ hm (n+1),
    blend_pulse _ _ _ _ hm n,layers,map_smul (base f c x),map_add tensor,LinearMap.add_apply]
  abel

end Bath
end Moat
