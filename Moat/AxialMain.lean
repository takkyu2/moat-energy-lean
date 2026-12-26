module

public import Moat.AxialSplit

/-! # The full axis sum has one spatial occupation form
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
theorem main_mass (h : Frame r Z) (hr : 28*r ≤ 1/4) (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4)
    (ht : t ≤ 1/4) (d : ℝ) (m : I) (x : Site L) (v : Wave (Space I (Site L))) :
    localMass (port d m (clip Z θ t) x) v =
      localMass (bin Z (field d m (core θ t)) x) v := by
  rw [bin,←exact_mass h,localMass,Fintype.sum_prod_type,sum_comm,localMass]
  have hz : Moat.lower (field d m (0 : Site L → ℝ) x) v = 0 := by
    change action d m v (packet 0 x) = 0
    rw [show packet (0 : Site L → ℝ) x = 0 from by funext; simp [packet],map_zero]
  refine sum_congr rfl fun p _ => ?_
  change (∑ o, ‖Moat.lower (field d m (clip Z θ t (o,p)) x) v‖^2) =
    ‖Moat.lower (field d m (list Z (core θ t) p) x) v‖^2
  rw [Fintype.sum_bool,combine]
  rcases split h hr hθ hθ' ht p with he|he <;> simp [he,hz]

theorem equal_response (h : ∀ w, localMass F w = localMass (G) w)
    (ha : 0 < a) (v : Wave (Space I (Site L))) :
    response F ha v = response G ha v := by
  apply le_antisymm
  · simpa only [one_mul] using Valve.compare F G ha ha zero_le_one
      (fun v => by rw [one_mul,Valve.charge,Valve.charge,h]) v
  simpa only [one_mul] using Valve.compare G F ha ha zero_le_one
    (fun v => by rw [one_mul,Valve.charge,Valve.charge,h]) v

theorem main_response (h : Frame r Z) (hr : 28*r ≤ 1/4) (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4)
    (ht : t ≤ 1/4) (d : ℝ) (m : I) (x : Site L) (ha : 0 < a) (v : Wave (Space I (Site L))) :
    response (port d m (clip Z θ t) x) ha v =
      response (bin Z (field d m (core θ t)) x) ha v :=
  equal_response (main_mass h hr hθ hθ' ht d m x) ha v

end Axial
end Moat
