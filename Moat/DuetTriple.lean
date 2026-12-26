module

public import Moat.DuetPair

/-! # The two conjugate total momenta of a symmetric three-particle tensor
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

abbrev Kernel (B : ℕ) := Site B → Site B → ℝ

def Full (Q : Site B) (T : Kernel B) :=
  (∀ p q, T p q = T q p) ∧ ∀ p q, T p q = T (Q-p-q) q

def mirror (T : Kernel B) (p q : Site B) := T (-p) (-q)

def lift (Q : Site B) (T : Kernel B) (p q : Site B) := band (Q-p-q) * T p q

def second (T : Kernel B) := (volume B)^2 * ∑ q, ∑ p, T p q ^ 2

def amplitude (Q : Site B) (T : Kernel B) (x p q : Site B) := (T p q : ℂ) * phase (Q-p-q) x

def wing (Q : Site B) (T : Kernel B) (x : Site B) := canvas (amplitude Q T x)

def joint (Q : Site B) (T : Kernel B) (x p q : Site B) :=
  coeff * amplitude Q T x p q + conj coeff * amplitude (-Q) (mirror T) x p q

def three (Q : Site B) (T : Kernel B) (x : Site B) := canvas (joint Q T x)

omit [NeZero B] in
theorem Full.mirrored (h : Full Q T) : Full (-Q) (mirror T) := by
  refine ⟨fun p q => h.1 _ _,fun p q => ?_⟩
  unfold mirror
  rw [h.2 (-p) (-q),show Q - -p - -q = -(-Q-p-q) by abel]

theorem components (Q : Site B) (T : Kernel B) (x y z : Site B) :
    three Q T x y z = coeff * wing Q T x y z + conj coeff * wing (-Q) (mirror T) x y z := by
  simp only [three,wing,canvas,spread,joint,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
  ring

theorem wing_sym (h : Full Q T) : Sym3 (wing Q T) := by
  constructor
  · intro x y z
    simp only [wing,canvas,spread,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    unfold amplitude
    rw [h.1 q p,show Q-q-p = Q-p-q by abel]
    ring
  intro x y
  funext z
  simp only [wing,canvas,spread]
  refine sum_congr rfl fun q _ => congrArg ((phase q z) * ·) ?_
  refine Fintype.sum_equiv (Equiv.subLeft (Q-q)) _ _ fun p => ?_
  simp only [amplitude,Equiv.subLeft_apply]
  rw [show Q-q-p = Q-p-q by abel,show Q-(Q-p-q)-q = p by abel,h.2 p q]
  ring

theorem three_sym (h : Full Q T) : Sym3 (three Q T) := by
  constructor
  · intro x y z
    rw [components,components,(wing_sym h).1 x y z,(wing_sym h.mirrored).1 x y z]
  intro x y
  funext z
  rw [components,components,(wing_sym h).2 x y,(wing_sym h.mirrored).2 x y]

end Duet
end Moat
