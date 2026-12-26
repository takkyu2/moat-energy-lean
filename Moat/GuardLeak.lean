module

public import Moat.GuardPair
public import Moat.GuardRetain

/-! # Cost of an arbitrary superposition of pairs against the core
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Guard
open Moat.Dual Moat.LocalTest Moat.Record
variable {X I : Type} [Fintype X] [Fintype I] {f z : X → ℂ} {G : I → X → ℂ} {a b : ℝ}


variable {J K : Type} [Fintype J] [Fintype K] {B : J → X → ℂ} {C : K → X → ℂ}

def Included (B : J → X → ℂ) (G : I → X → ℂ) : Prop :=
  ∀ ψ : Wave X, localMass B ψ ≤ localMass G ψ

def join (B : J → X → ℂ) (C : K → X → ℂ) : J ⊕ K → X → ℂ :=
  Sum.elim B C

theorem mass_join (B : J → X → ℂ) (C : K → X → ℂ) (ψ : Wave X) :
    localMass (join B C) ψ = localMass B ψ + localMass C ψ := by
  simp only [localMass,Fintype.sum_sum_type,join,Sum.elim_inl,Sum.elim_inr]

theorem penalty_join (f : X → ℂ) (B : J → X → ℂ) (C : K → X → ℂ) (a : ℝ) :
    penalty f (join B C) a = penalty f B a + penalty f C a := by
  simp only [penalty,Fintype.sum_sum_type,join,Sum.elim_inl,Sum.elim_inr]

theorem left (B : J → X → ℂ) (C : K → X → ℂ) :
    Included B (join B C) := by
  intro ψ
  rw [mass_join]
  exact le_add_of_nonneg_right (mass_nonneg ..)

theorem right (B : J → X → ℂ) (C : K → X → ℂ) :
    Included C (join B C) := by
  intro ψ
  rw [mass_join]
  exact le_add_of_nonneg_left (mass_nonneg ..)

theorem Included.trans (h : Included B G) (h' : Included G C) :
    Included B C := fun φ => (h φ).trans (h' φ)

theorem Included.twice_le (h : Included B G) (ψ : Wave X) : twice B ψ ≤ twice G ψ := by
  have he := sum_le_sum (s:=univ) fun i _ => h (lower (B i) ψ)
  unfold localMass at he
  refine he.trans ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => le_trans ?_ (h (lower (G j) ψ))
  simp only [localMass,lower_comm (G j),le_refl]

theorem Included.core_bound (h : Included B G) (hf : weight f ≤ a) (ha : 0 < a) (ψ : Wave X) :
    a*‖core f G ha ψ‖^2 + localMass B (core f G ha ψ) ≤ ‖ψ‖^2 :=
  (add_le_add le_rfl (h _)).trans (charged hf G ha ψ)

theorem Included.pair_limit (h : Included B G) (ha : 0 < a) (f : X → ℂ) (ψ : Wave X) :
    twice B (core f G ha ψ) + a*localMass B (core f G ha ψ) ≤ ‖lower f ψ‖^2 :=
  (add_le_add (h.twice_le _) (mul_le_mul_of_nonneg_left (h _) ha.le)).trans
    (quadratic ha f G ψ)

theorem norm_square (ha : 0 < a) (f : X → ℂ) (G : I → X → ℂ) (ψ : Wave X) :
    a^2*‖core f G ha ψ‖^2 ≤ ‖lower f ψ‖^2 := by
  have hh := denom_square (d:=a) (modes f G) (core f G ha ψ)
  rw [core_eq] at hh
  linarith only [hh,seed_lower ha f ψ,sq_nonneg ‖occ (modes f G) (core f G ha ψ)‖,
    mul_nonneg ha.le (mass_nonneg (modes f G) (core f G ha ψ))]

theorem paired_bound (h : Included B G) (ht : trace B ≤ a) (ha : 0 < a) (f : X → ℂ)
    {c : J → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1) (ψ : Wave X) :
    ‖pairs B c (core f G ha ψ)‖^2 ≤ 6*‖lower f ψ‖^2 := by
  refine (pairs_bound hc ..).trans ?_
  have hm := mul_le_mul_of_nonneg_right ht (mass_nonneg B (core f G ha ψ))
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (trace_nonneg B) ht 2)
    (sq_nonneg ‖core f G ha ψ‖)
  linarith only [hm,hh,twice_nonneg B (core f G ha ψ),norm_square ha f G ψ,
    h.pair_limit ha f ψ]

end Guard
end Moat
