module

public import Moat.AxialPin

/-! # Two explicitly separated angular lists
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
local notation "𝒴" => Aperture.disk L r
local notation "𝒲" => Aperture.disk L (r+16*s)

theorem ends (h : Frame u W) (hy : Frame (d/16) Y) (hz : Plateau.Window s r ε Z)
    (hα : 0 < α) (he : 0 ≤ ε) (hs : 2*(r+16*s) ≤ ε*α)
    (ht : 0 < θ) (ht' : 2*θ ≤ α/4) (ht₀ : 2*θ ≤ η/2) (hd : d ≤ η/2) (he' : η ≤ 1/2) :
    Patchwork.Ends α η (1+ε) (mask W Y θ d) (beam α d Y Z 𝒴) :=
  EdgeMask.joint hy hz hα he hs ht ht' ht₀ hd he'
    (fun _ _ _ hk => left_ne_zero_of_mul hk) (first_sq h Y θ d)

theorem apart {m : Bool → J → Site L → ℝ}
    (hp : Patchwork.Ends α η A (mask W Y θ d) m)
    (hy : Frame (d/16) Y) (ht : t ≤ d/4) : Receiver.disjoint (clip W θ t) := by
  have he (o : Bool) (i : Label L) (k : Site L) (hk : clip W θ t (o,i) k ≠ 0) :
      mask W Y θ d o i k ≠ 0 := by
    change Receiver.groups (clip W θ t) o i k ≠ 0 at hk
    rw [←restrict_eq hy ht,Cutback.restrict,cut] at hk
    split at hk
    · exact hk
    contradiction
  intro o o' hn i j k
  by_contra h
  exact hn (hp.unique (he _ _ _ (left_ne_zero_of_mul h)) (he _ _ _ (right_ne_zero_of_mul h)))

theorem clip_inside (ht : t < d) (W : Finset (Site L)) (θ : ℝ) :
    Receiver.inside d (clip W θ t) := by
  intro j k hk
  have hi : k ∉ shell L t := fun he => ht.not_ge (hk.trans (mem_shell.mp he))
  simp [clip,list,cut,hi]

theorem cost_pos : 0 < price := by
  have := expense_pos
  unfold price cost
  positivity

theorem clip_eq (W : Finset (Site L)) (θ t : ℝ) (o : Bool) (i : Label L) :
    Receiver.groups (clip W θ t) o i = list W (cut (shell L t) (tip θ o)) i := rfl

end Axial
end Moat
