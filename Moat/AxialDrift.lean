module

public import Moat.AxialMain

/-! # Summing the two auxiliary response errors with different spatial averages
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Axial
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
open Moat.Pane
variable {x y z i j : Site L} {f g : Site L → ℝ} {X P H : ℝ}
open Moat.EdgeMask Moat.Shear
variable {o : Bool} {θ R u : ℝ}
open Moat.Mirror Moat.Receiver Moat.LocalTest Moat.Guard
variable {I : Type} [Fintype I] {m : I} {v : Wave (Space I (Site L))}

open Moat.Valve
variable {G : Site L → Space I (Site L) → ℂ} {a c D : ℝ}
    {F : J → Space I (Site L) → ℂ}
variable {K : Type} [Fintype K] {A₀ : Site L → K → Space I (Site L) → ℂ}
    {B₀ : Site L → Space I (Site L) → ℂ}
variable {e : Bool → Site L → ℝ} {Q : J → Site L → ℝ}
    {i₀ i₁ i₂ i₃ : I} {ψ : Wave (Site L)} {β : ℝ}
def Narrow (u : ℝ) (Q : J → Site L → ℝ) :=
  ∀ j, ∃ i, ∀ k, Q j k ≠ 0 → gap k i ≤ u

def drift (b s : ℝ) (d : ℝ) (i₁ i₂ : I) (e : Bool → Site L → ℝ)
    (Q : J → Site L → ℝ) (v : Wave (Space I (Site L))) :=
  (20000000^4 * ∑ o, localMass (field d i₁ (e o)) v) +
  s^2 * (fee b * (20000000^4 * ∑ j, localMass (field d i₂ (Q j)) v))

theorem extras (h : Frame r (pieces L r)) (h₀ : r ≤ 1/42) (hb : 0 ≤ b)
    (hd : extent b*r ≤ 1/2) (hl : 1 ≤ r*L) (hq : Narrow (b*r) Q)
    (ha : 0 < a) (hf : ∀ y, weight (G y) ≤ a)
    (s d : ℝ) (i₁ i₂ : I) (e : Bool → Site L → ℝ)
    (v : Wave (Space I (Site L))) :
    (∑ x, ∑ j, response (bin (pieces L r) G x) ha
      (Moat.lower (extra d i₁ i₂ s (parts (pieces L r) e) Q x j) (Moat.lower (G x) v))) ≤
      drift b s d i₁ i₂ e Q v := by
  simp only [extra,Fintype.sum_sum_type,Guard.join,Sum.elim_inl,Sum.elim_inr,scaled,
    lower_scale,response_smul,sum_add_distrib,←mul_sum,drift]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (sq_nonneg s))
  · conv => lhs;arg 2;ext x;rw [Fintype.sum_prod_type]
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun o _ => list_spread (mesh h h₀ hl) ha hf d i₁ (e o) v
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  obtain ⟨i,hi⟩ := hq j
  exact narrow_spread h h₀ hb hd hl hi ha hf d i₂ v

end Axial
end Moat
