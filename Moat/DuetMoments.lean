module

public import Moat.DuetTriple

/-! # Exact one-site trimer weight and kinetic multiplier
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Duet
open Moat.Graft
variable {B : ℕ} [NeZero B] {Q p q x : Site B} {a b c d t n : ℝ}
    {f : Site B → ℝ} {T : Site B → Site B → ℝ}

theorem factor (Q : Site B) (T : Kernel B) (x p q : Site B) :
    joint Q T x p q = phase (-(p+q)) x * mix Q x (T p q) (T (-p) (-q)) := by
  unfold joint amplitude mirror mix ray
  rw [show Q-p-q = Q + -(p+q) by abel,show -Q-p-q = -Q + -(p+q) by abel,
    add_left,add_left,map_mul,neg_left Q]
  ring

theorem joint_sq (h : Axis Q) (T : Kernel B) (x p q : Site B) :
    ‖joint Q T x p q‖^2 = (T p q^2 + T (-p) (-q)^2)/2 := by
  rw [factor,norm_mul,phase_norm,one_mul,mix_norm h]

theorem neg_sum (T : Kernel B) :
    ∑ q, ∑ p, T (-p) (-q)^2 = ∑ q, ∑ p, T p q^2 :=
  Fintype.sum_equiv (Equiv.neg _) _ _ fun _ =>
    Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl

theorem three_weight (h : Axis Q) (T : Kernel B) (x : Site B) :
    square (three Q T x) = second T := by
  rw [three,area,second]
  simp only [joint_sq h,←sum_div,sum_add_distrib,neg_sum]
  ring

theorem amplitude_stencil (Q : Site B) (T : Kernel B) :
    stencil (amplitude Q T) = amplitude Q (lift Q T) := by
  funext x p q
  change stencil (fun y => (T p q:ℂ)*phase (Q-p-q) y) x = _
  rw [pure,amplitude,lift,Complex.ofReal_mul]
  ring

theorem lift_mirror (Q : Site B) (T : Kernel B) : lift (-Q) (mirror T) = mirror (lift Q T) := by
  funext p q
  unfold lift mirror
  rw [show -Q-p-q = -(Q- -p- -q) by abel,reflect]

theorem joint_stencil (Q : Site B) (T : Kernel B) : stencil (joint Q T) = joint Q (lift Q T) := by
  have he (q : Site B) (U : Kernel B) (c : ℂ) (x p r : Site B) :
      stencil (fun y => c * amplitude q U y p r) x = c * amplitude q (lift q U) x p r := by
    rw [←amplitude_stencil]
    simp only [stencil,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  funext x p q
  change stencil (fun y => joint Q T y p q) x = _
  unfold joint
  rw [HC.stencil_add,he,he,lift_mirror]

theorem three_stencil (Q : Site B) (T : Kernel B) : stencil (three Q T) = three Q (lift Q T) := by
  funext x
  unfold three
  rw [canvas_stencil,joint_stencil]

end Duet
end Moat
