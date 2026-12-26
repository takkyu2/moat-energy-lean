module

public import Moat.Roving

/-! # Subdividing the outgoing list without changing its mass
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Roving
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ascent Moat.Pane
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Cloud Moat.Axial Moat.Receiver Moat.Mirror
variable {x z H δ w m β u c b : ℝ} {N : ℕ} {ψ : Wave (Site L)} {Z : Finset (Site L)}
    {Q : Bool → J → Site L → ℝ} {e : Bool → Site L → ℝ}
    {θ : ℝ} {I : Type} [Fintype I] [Nonempty I] {i₀ i₁ i₂ i₃ : I}
open Moat.Dual Moat.LocalTest
variable {y : Site L} {o : Bool} {K : Type} [Fintype K]
    {V : Site L → Bool × K → Op I (Site L)} {P : Bool → K → Site L → ℝ}
    {E : Type} [Fintype E] {F : Bool × K → Site L → ℝ}
    {g : Site L → ℝ} {a s : ℝ}
open Moat.Aperture Moat.Across
variable {y₀ y₁ : Site L} {Y W : Finset (Site L)} {f : Site L → ℝ}
    {F₀ : K → Site L → ℝ} {R D : ℝ}
def grid (Z : Finset (Site L)) (Q : Bool → J → Site L → ℝ)
    (o : Bool) (p : J × Site L) := Axial.block Z (Q o p.1) p.2

omit [Fintype J] in
theorem narrow (h : Narrow a (bothAxes Q)) (Z : Finset (Site L)) :
    Narrow a (bothAxes (grid Z Q)) := by
  rintro ⟨o,j,p⟩
  obtain ⟨i,hi⟩ := h (o,j)
  exact ⟨i,fun _ hk => hi _ (left_ne_zero_of_mul hk)⟩

omit [Fintype J] in
theorem inside (h : ∀ o, Receiver.inside a (Q o)) (Z : Finset (Site L)) (o : Bool) :
    Receiver.inside a (grid Z Q o) := by
  rintro ⟨j,p⟩ k hk
  rw [grid,Axial.block,h o j k hk,zero_mul]

theorem square (h : Frame r Z) (Q : Bool → J → Site L → ℝ) (o : Bool) (k : Site L) :
    ∑ i, (grid Z Q o i k)^2 = ∑ j, (Q o j k)^2 := by
  rw [Fintype.sum_prod_type]
  simp only [grid,Axial.block,mul_pow,←mul_sum,exact_sum h,mul_one]

theorem area_eq (h : Frame r Z) (Q : Bool → J → Site L → ℝ) (o : Bool) :
    ∑ i, area (grid Z Q o i) = ∑ j, area (Q o j) := by
  unfold area
  rw [sum_comm]
  simp_rw [square h]
  exact sum_comm

theorem mass_eq (h : Frame r Z) (Q : Bool → J → Site L → ℝ) (ψ : Wave (Site L)) :
    ∑ i, Spectral.mass ψ (bothAxes (grid Z Q) i) =
      ∑ j, Spectral.mass ψ (bothAxes Q j) := by
  rw [sum_mass,sum_mass]
  exact sum_congr rfl fun k _ => congrArg (· * ‖mode k ψ‖^2) (by
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun o _ => square h Q o k)

omit [Nonempty I] in
theorem charge (h : Frame r (pieces L r)) (hd : extent 1*r ≤ 1/2)
    (hl : 1 ≤ r*L) (hn : Narrow r (bothAxes Q))
    (d : ℝ) (j : I) (o : Bool) (x y : Site L) (v : Wave (Space I (Site L))) :
    (‖brick (pieces L r) x y‖^4)^2*localMass (port d j (Q o) x) v ≤
      Axial.fee 1*localMass (port d j (bothAxes (grid (pieces L r) Q)) y) v := by
  have h₁ : localMass (port d j (grid (pieces L r) Q o) y) v ≤
      localMass (port d j (bothAxes (grid (pieces L r) Q)) y) v :=
    part (by_common Unit (grid (pieces L r) Q)) d j y (o,()) v
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by norm_num [Axial.fee,extent]))
  rw [localMass,localMass,Fintype.sum_prod_type,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨k,hk⟩ := hn (o,i)
  exact focus h hd hl (g:=Q o i) hk x y (action d j v)

end Roving
end Moat
