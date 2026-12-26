module

public import Moat.BathDilation
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Coherent reservoirs as finite sums of fixed-number vectors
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


variable (t : X → ℂ)

def sector : ℕ → Wave X
  | 0 => basisKet 0
  | n+1 => ((n:ℂ)+1)⁻¹ • raise (conj t) (sector n)

theorem sector_succ (n : ℕ) :
    sector t (n+1) = ((n:ℂ)+1)⁻¹ • raise (conj t) (sector t n) := rfl

theorem sector_fixed (n : ℕ) : Fixed n (sector t n) := by
  induction n with
  | zero => simpa [sector] using fixed_basis (0 : Occ X)
  | succ n ih =>
    rw [sector]
    intro m hm
    exact (ih.raise (conj t)) m (Finsupp.support_smul hm)

theorem sector_vac (x : X) : ann x (sector t 0) = 0 := ann_zero _ _ rfl

theorem sector_ann (n : ℕ) (x : X) :
    ann x (sector t (n+1)) = t x • sector t n := by
  induction n with
  | zero =>
    rw [sector_succ,map_smul,ann_raise,sector_vac]
    simp
  | succ n ih =>
    rw [sector_succ,map_smul,ann_raise,ih,map_smul]
    have h₀ : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h₁ : ((n+1:ℕ):ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
    have hv : raise (conj t) (sector t n) = ((n:ℂ)+1) • sector t (n+1) := by
      rw [sector_succ,smul_inv_smul₀ h₀]
    rw [hv,inv_smul_eq_iff₀ h₁,show (conj t) x = conj (t x) by rfl,starRingEnd_self_apply,Nat.cast_add,Nat.cast_one]
    module

theorem sector_sq (n : ℕ) :
    ‖sector t n‖^2 = weight t ^ n / (n.factorial : ℝ) := by
  induction n with
  | zero => simp [sector]
  | succ n ih =>
    have hs := (sector_fixed t (n+1)).mass
    simp only [sector_ann,norm_smul,mul_pow,←sum_mul,ih,Nat.cast_add,Nat.cast_one] at hs
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ (weight t)]
    rw [←mul_right_inj' (by positivity : (n:ℝ)+1 ≠ 0),←hs,weight]
    field_simp

def pulse (N : ℕ) := ∑ k ∈ range N, sector t k

theorem pulse_succ (n : ℕ) : pulse t (n+1) = pulse t n + sector t n :=
  sum_range_succ ..

theorem pulse_ann (n : ℕ) (x : X) : ann x (pulse t (n+1)) = t x • pulse t n := by
  rw [pulse,sum_range_succ',map_add,map_sum,sector_vac,add_zero,pulse,smul_sum]
  simp only [sector_ann]

theorem pulse_sq (n : ℕ) : ‖pulse t n‖^2 =
    ∑ i ∈ range n, weight t ^ i / (i.factorial : ℝ) := by
  induction n with
  | zero => simp [pulse]
  | succ n ih =>
    have hh : ⟪pulse t n,sector t n⟫_ℂ = 0 := by
      rw [pulse,sum_inner]
      exact sum_eq_zero fun i hi => Lift.disjoint (sector_fixed t i)
        (sector_fixed t n) (mem_range.mp hi).ne
    rw [pulse_succ,←inner_norm_sq,inner_add_left,inner_add_right,inner_add_right,hh,
      ←inner_conj_symm (sector t n) (pulse t n)]
    simp only [hh,map_zero,zero_add,add_zero,Complex.add_re,inner_norm_sq,sector_sq,
      sum_range_succ,ih]

end Bath
end Moat
