module

public import Moat.AxialResponse

/-! # The two local estimates summed against the inverse occupation kernel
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
def bin (Z : Finset (Site L)) (G : Site L → Space I (Site L) → ℂ) (x : Site L) :=
  Valve.window (Valve.square (window Z) x) G

theorem list_spread (hp : Valve.Mesh (window Z) H D) (ha : 0 < a)
    (hf : ∀ y, weight (G y) ≤ a) (d : ℝ) (m : I) (g : Site L → ℝ)
    (v : Wave (Space I (Site L))) :
    (∑ x, ∑ j, response (bin Z G x) ha
      (Moat.lower (port d m (list Z g) x j) (Moat.lower (G x) v))) ≤
      D^4 * localMass (field d m g) v := by
  simp_rw [list_response]
  rw [sum_comm,localMass,mul_sum]
  refine sum_le_sum fun y _ => ?_
  refine le_trans ?_ (hp.local_mean G ha hf y (Moat.lower (field d m g y) v))
  exact le_of_eq (sum_congr rfl fun x _ => by rw [hp.squared.sym x y,lower_comm,bin])

theorem narrow_spread (h : Frame r (pieces L r)) (h₀ : r ≤ 1/42)
    (hb : 0 ≤ b) (hd : extent b*r ≤ 1/2) (hl : 1 ≤ r*L)
    (hg : ∀ k, g k ≠ 0 → gap k i ≤ b*r)
    (ha : 0 < a) (hf : ∀ y, weight (G y) ≤ a) (d : ℝ) (m : I)
    (v : Wave (Space I (Site L))) :
    (∑ x, response (bin (pieces L r) G x) ha
      (Moat.lower (field d m g x) (Moat.lower (G x) v))) ≤
      fee b * (20000000^4 * localMass (field d m g) v) := by
  have hp := mesh h h₀ hl
  refine (sum_le_sum fun x _ => narrow_response h hb hd hl hg
    (bin (pieces L r) G x) ha d m x (Moat.lower (G x) v)).trans ?_
  rw [←mul_sum,sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold fee;positivity)
  rw [localMass,mul_sum]
  refine sum_le_sum fun y _ => ?_
  refine le_trans ?_ (hp.nearby G ha hf y (Moat.lower (field d m g y) v))
  exact le_of_eq (sum_congr rfl fun x _ => by rw [lower_comm,bin])

end Axial
end Moat
