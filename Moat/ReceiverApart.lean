module

public import Moat.ReceiverJoint
public import Moat.RayLoad
public import Moat.RayLimit

/-! # Orthogonality, pullback and total weight of private packet lists
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Receiver
open Moat.Dual Moat.LocalTest Moat.Guard Moat.Mirror
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {X I K H : Type} [Fintype X] [Fintype I] [Fintype K] [Fintype H]
    {a b c d t r s : ℝ}
open Moat.Chords Moat.Spectral
variable [Nonempty I] {δ D : ℝ} {i j : I} {k y : Site L}
    {f : Site L → ℝ} {p : K → Site L → ℝ} {q : J → Site L → ℝ}
    {B : K → H → Site L → ℝ} {Q : J → Site L → ℝ}
variable {E : Type} [Fintype E]
    {e : E → Site L → ℝ} {o : I} {U : Mirror.Test I L}
variable {l : I} {x z : ℝ}
open Moat.Ascent
variable {A C Y P R α η β γ ε ρ : ℝ}
    {u : Bool → K → Site L → ℝ} {w : Bool → H → Site L → ℝ}
    {W : Site L → Bool × K × H → ℝ}
    {T : Site L → (Bool × K) × H → Op I (Site L)}
    {F : Bool → H → Site L → ℝ} {V : Site L → Bool × K → Op I (Site L)}
open Moat.Patchwork
variable {ψ : Wave (Site L)} {N : ℕ}
variable {p₀ : Bool × K → Site L → ℝ} {g D₁ D₂ : ℝ}
open Moat.Valve
variable {f₁ : K → Site L → ℝ} {f₂ : H → Site L → ℝ}

omit [Nonempty I] [Fintype K] [Fintype H] in
theorem apart_colors (h : i ≠ l) (r : ℝ)
    (f₁ : K → Site L → ℝ) (f₂ : H → Site L → ℝ) (y : Site L) :
    Apart (port r i f₁ y) (port r l f₂ y) :=
  fun _ _ => Mirror.separate h _ _ _

omit [Nonempty I] [Fintype K] [Fintype H] [Fintype E] in
theorem apart_extra (hi : i ≠ o) (hj : i ≠ j) (r s : ℝ)
    (f₁ : K → Site L → ℝ) (e : E → Site L → ℝ) (F : Bool → H → Site L → ℝ)
    (y : Site L) : Apart (port r i f₁ y) (extra r o j s e (bothAxes F) y) := by
  rintro k (u|u)
  · exact Mirror.separate hi r _ _
  apply Record.orth_rev
  change overlap (Guard.scale s (port r j (bothAxes F) y u)) _ = 0
  simp only [overlap_scale,port,Mirror.separate hj.symm,mul_zero]

def groups (p₀ : Bool × K → Site L → ℝ) (v : Bool) (k : K) := p₀ (v,k)

def disjoint (p₀ : Bool × K → Site L → ℝ) :=
  ∀ v v', v ≠ v' → ∀ k j q, p₀ (v,k) q*p₀ (v',j) q = 0

omit [Fintype K] in
theorem split_apart (hr : 1 < r) (hp : disjoint p₀) (i : I) (y : Site L) :
    ∀ v v', v ≠ v' → Apart (port r i (groups p₀ v) y) (port r i (groups p₀ v') y) := by
  intro v v' hh k j
  unfold port
  rw [private_gram hr,packet_overlap]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun q _ => ?_)
  rcases mul_eq_zero.mp (hp _ _ hh k j q) with he|he <;> simp [groups,he]

theorem mass_pull (hr : 1 < r) (i : I) (p : K → Site L → ℝ) (ψ : Wave (Site L)) :
    ∑ y, localMass (port r i p y) (record I r ψ) = ∑ k, Spectral.mass ψ (p k) := by
  simp only [localMass,port,private_lower hr,preserve I hr]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => packet_mass ..

theorem seed_through {F : K → X → ℂ} {u : X → ℂ}
    (hu : weight u ≤ t) (ht : 0 < t) (hf : ∀ k, overlap u (F k) = 0) (v : Wave X) :
    localMass F (Record.seed u ht v) ≤ localMass F v := by
  refine sum_le_sum fun k _ => ?_
  rw [Record.seed_free ht (Record.orth_rev (hf k))]
  exact Record.seed_bound hu ht _

end Receiver
end Moat
