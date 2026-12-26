module

public import Moat.Receiver
public import Moat.CradleBasis

/-! # Moving a protected incoming annihilator through the resolvent
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aegis

open Moat.LocalTest Moat.Guard Moat.Receiver
variable {X I J K : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K]
  {F : I → X → ℂ} {G : J → X → ℂ} {H Q : K → X → ℂ}
  {a b c r s : ℝ}

def Orth (Q : K → X → ℂ) (b : ℝ) : Prop :=
  (∀ j k, j ≠ k → overlap (Q j) (Q k) = 0) ∧ ∀ j, weight (Q j) ≤ b

def Apart (Q : K → X → ℂ) (F : I → X → ℂ) : Prop :=
  ∀ j i, overlap (Q j) (F i) = 0

theorem right_scale (r : ℝ) (f z : X → ℂ) :
    overlap f (scale r z) = (r:ℂ)*overlap f z := by
  simp only [overlap,scale,map_mul,Complex.conj_ofReal,mul_sum,mul_left_comm (f _)]

def addGuard (G : J → X → ℂ) (s : ℝ) (Q : K → X → ℂ) := Guard.join G (scaled s Q)

def chain (F : I → X → ℂ) (G : J → X → ℂ) (s : ℝ) (Q : K → X → ℂ) :=
  Guard.join F (addGuard G s Q)

theorem correction (hQ : Orth Q b) (hF : Apart Q F) (hG : Apart Q G)
    (s : ℝ) (k : K) (v : Wave X) :
    (∑ i, overlap (Q k) (chain F G s Q i) • lower (chain F G s Q i) v) =
      ((s^2*weight (Q k):ℝ):ℂ) • lower (Q k) v := by
  simp only [chain,addGuard,Guard.join,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    hF k,hG k,zero_smul,sum_const_zero,zero_add]
  rw [sum_eq_single k]
  · rw [scaled,right_scale,overlap_self,lower_scale,smul_smul]
    push_cast
    congr 1
    ring
  · intro l _ h
    rw [scaled,right_scale,hQ.1 k l (Ne.symm h),mul_zero,zero_smul]
  · simp

def active (F : I → X → ℂ) (G : J → X → ℂ) (s : ℝ) (Q : K → X → ℂ)
    (ha : 0 < a) := arm F (addGuard G s Q) ha

theorem commute (hQ : Orth Q b) (hF : Apart Q F) (hG : Apart Q G)
    (s : ℝ) (ha : 0 < a) (k : K) (v : Wave X) :
    let R := resolve (chain F G s Q) ha
    R (lower (Q k) v) = lower (Q k) (R v) +
      ((s^2*weight (Q k):ℝ):ℂ) • R (lower (Q k) (R v)) := by
  dsimp only
  apply denom_injective (chain F G s Q) ha
  rw [solution,map_add,map_smul,solution]
  have he := lower_denom (d:=a) (chain F G s Q) (resolve (chain F G s Q) ha v) (Q k)
  rw [solution,correction hQ hF hG] at he
  exact he

theorem pull (hQ : Orth Q b) (hF : Apart Q F) (hG : Apart Q G)
    (s : ℝ) (ha : 0 < a) (k : K) (i : I) (v : Wave X) :
    let R := resolve (chain F G s Q) ha
    let A := active F G s Q ha
    A i (lower (Q k) v) = lower (Q k) (A i v) +
      ((s^2*weight (Q k):ℝ):ℂ) • A i (lower (Q k) (R v)) := by
  have hh := congrArg (lower (F i)) (commute hQ hF hG s ha k v)
  rw [map_add,map_smul,lower_comm (F i) (Q k)] at hh
  exact hh

end Aegis
end Moat
