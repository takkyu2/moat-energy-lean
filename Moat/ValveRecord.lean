module

public import Moat.ValveSeed
public import Moat.ValveSpatial
public import Moat.ValveCloud

/-! # The signal and both costs with no regularity of the input state
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Valve
open LocalTest Guard Moat.Dual
variable {X I J H : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype H]
    {a b c t : ℝ} {f g : X → ℂ} {F : I → X → ℂ} {G : J → X → ℂ}
    {φ ψ : Wave X}

open Moat.Record
variable {P : I → I → ℝ} {D : ℝ} {B U : I → X → ℂ}

omit [Fintype I] in
theorem Apart.window (Q : I → ℝ) (h : Apart F B) (y : I) (i : I) :
    overlap (F y) (Valve.window Q B i) = 0 := by
  apply orth_rev
  rw [Valve.window,overlap_scale,h.flip i y,mul_zero]

theorem seed_mass (Q : I → ℝ) (h : Apart U F) (ht : 0 < t) (y : I)
    (hu : weight (U y) ≤ t) (v : Wave X) :
    localMass (window Q F) (seed (U y) ht v) ≤ localMass (window Q F) v := by
  apply sum_le_sum
  intro i _
  rw [seed_free ht (orth_rev (h.window Q y i))]
  exact seed_bound hu ht _

def read (P : I → I → ℝ) (F B U : I → X → ℂ) (ha : 0 < a) (hc : 0 < c) (y : I) :=
  gate (window (square P y) F) (window (square P y) B) ha ∘ₗ seed (U y) hc

def signal (P : I → I → ℝ) (F B U : I → X → ℂ)
    (ha : 0 < a) (hc : 0 < c) (v : Wave X) :=
  ∑ y, (⟪read P F B U ha hc y v,lower (U y) (lower (U y) v)⟫_ℂ).re

def cost (P : I → I → ℝ) (F B U : I → X → ℂ)
    (ha : 0 < a) (hc : 0 < c) (v : Wave X) :=
  ∑ y, budget (window (square P y) F) (window (square P y) B) ha (seed (U y) hc v)

structure Modes (F B U : I → X → ℂ) (c : ℝ) : Prop where
  fb : Apart F B
  uf : Apart U F
  ub : Apart U B
  first : ∀ i, weight (F i) ≤ c
  second : ∀ i, weight (U i) ≤ c

namespace Modes
variable (m : Modes F B U c)
include m

theorem bounded (P : I → I → ℝ) (ha : 0 < a) (hc : 0 < c) (y : I) (v : Wave X) :
    ‖read P F B U ha hc y v‖ ≤ ‖v‖ := by
  rw [read,LinearMap.comp_apply]
  exact (contraction (Mesh.shifted m.fb) ha _).trans
    (le_of_sq_le_sq (seed_bound (m.second y) hc v) (norm_nonneg _))

theorem one (P : I → I → ℝ) (ha : 0 < a) (hc : 0 < c) (y : I)
    (h : lower (U y) ψ = lower (F y) ψ) :
    ‖lower (F y) ψ‖^2 ≤
      (⟪read P F B U ha hc y ψ,lower (U y) (lower (U y) ψ)⟫_ℂ).re +
      defect (window (square P y) F) (window (square P y) B) ha (lower (F y) ψ) +
      2*c*‖ψ‖^2 := by
  have he := seed_signal (passive (Mesh.shifted m.fb) ha
    (m.uf.window (square P y) y) (m.ub.window (square P y) y)) hc ψ
  conv at he => lhs;rw [h]
  rw [read,LinearMap.comp_apply,defect]
  linarith only [he,mul_le_mul_of_nonneg_right (m.second y) (sq_nonneg ‖ψ‖)]

theorem capture (p : Mesh P b D) (ha : 0 < a) (hc : 0 < c) (ht : c ≤ a)
    (h : ∀ y, lower (U y) ψ = lower (F y) ψ) :
    3*localMass F ψ ≤ 4*signal P F B U ha hc ψ +
      Fintype.card I * ((a+12*c)*‖ψ‖^2) + 4*D^4*localMass B ψ := by
  have he := sum_le_sum (s:=univ) fun y _ => m.one P ha hc y (h y)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at he
  have hm := p.mean_defect m.fb ha m.first ht ψ
  unfold signal localMass at *
  linarith only [he,hm]

theorem payment (p : Kernel P) (ha : 0 < a) (hc : 0 < c) (v : Wave X) :
    4*a*cost P F B U ha hc v ≤ Fintype.card I*(a*‖v‖^2) + localMass F v + localMass B v := by
  have ht (y : I) : 4*a*budget (window (square P y) F) (window (square P y) B) ha
      (seed (U y) hc v) ≤ a*‖v‖^2 + localMass (window (square P y) F) v +
        localMass (window (square P y) B) v :=
    (joint (Mesh.shifted m.fb) ha _).trans (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (seed_bound (m.second y) hc v) ha.le)
        (seed_mass _ m.uf hc y (m.second y) v)) (seed_mass _ m.ub hc y (m.second y) v))
  have he := sum_le_sum (s:=univ) fun y _ => ht y
  rw [sum_add_distrib,sum_add_distrib,mean_mass p.squared,mean_mass p.squared,
    ←mul_sum,sum_const,card_univ,nsmul_eq_mul] at he
  exact he

end Modes
end Valve
end Moat
