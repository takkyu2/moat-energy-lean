module

public import Moat.FacetWide

/-! # Reassemble the observable and cancel all lifts at full volume
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Facet

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {M : Family L (CenterIndex d) (CenterIndex d)}
variable {w : ℝ} {i j : CenterIndex d} {k' l' : Site L}
variable {m n : ℕ} {G : ℕ → ℝ}

def detector (ψ : Wave (Site L)) (M : Family L (CenterIndex d) (CenterIndex d))
    (σ p : ℝ) (Z : Finset (Site L)) (W : ℕ → Finset (Site L)) : Square L :=
  Side.residual ψ (keep M (far p)) σ Z + together ψ M σ p W

theorem symmetric (ψ : Wave (Site L)) (M : Family L (CenterIndex d) (CenterIndex d))
    (σ p : ℝ) (Z : Finset (Site L)) (W : ℕ → Finset (Site L)) :
    Symmetric (detector ψ M σ p Z W) := by
  intro k q
  simp only [detector,Pi.add_apply,together]
  rw [residual_sym ψ (keep M (far p)) σ Z k q]
  exact congrArg (_ + ·) (sum_congr rfl fun g _ => residual_sym ψ _ σ (W g) k q)

theorem rect_test (ψ : Wave (Site L)) (M : Family L (CenterIndex d) (CenterIndex d))
    (σ p : ℝ) (Z : Finset (Site L)) (W : ℕ → Finset (Site L)) (S T : Finset (Site L)) :
    rect (detector ψ M σ p Z W) S T =
      rect (Side.residual ψ (keep M (far p)) σ Z) S T +
      rect (together ψ M σ p W) S T := by
  simp only [rect,detector,Pi.add_apply,sum_add_distrib]

theorem all_groups (ψ : Wave (Site L)) (M : Family L (CenterIndex d) (CenterIndex d))
    (U : VectorMask L (CenterIndex d) (CenterIndex d)) (hp : 0 < p) (k q : Site L) :
    bundle ψ (keep M (far p)) U k q +
      ∑ g ∈ groups p, bundle ψ (keep M (near p g)) U k q =
      bundle ψ M U k q := by
  simp only [restrict]
  simp only [bundle]
  conv => lhs;rhs;rw [sum_comm]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_or_ge p |point i-point j| with h|h
  · simp [clip,far,near,h,not_le.mpr h]
  rw [sum_eq_single_of_mem (bin p i) (assigned hp i)]
  · have hi : near p (bin p i) i j := ⟨h,rfl⟩
    have hf : ¬far p i j := not_lt.mpr h
    simp [clip,hf,hi]
  intro g _ hg
  have hi : ¬near p g i j := fun he => hg he.2.symm
  simp [clip,hi]

theorem constant (ψ : Wave (Site L)) (M : Family L (CenterIndex d) (CenterIndex d))
    (σ : ℝ) (hp : 0 < p) (Z : Finset (Site L)) :
    detector ψ M σ p Z (fun _ => Z) = Side.residual ψ M σ Z := by
  funext k q
  exact all_groups ψ M _ hp k q

theorem full (hψ : State .hard N ψ) (M : Family L (CenterIndex d) (CenterIndex d))
    (σ : ℝ) (hp : 0 < p) (Z : Finset (Site L)) (W : ℕ → Finset (Site L)) :
    rect (detector ψ M σ p Z W) univ univ =
      rect (model ψ M (panels σ) (panels σ)) univ univ := by
  rw [←residual_full hψ M σ Z,←constant ψ M σ hp Z,rect_test,rect_test,together_rect,together_rect]
  simp only [residual_full hψ]

end Facet
end Moat
