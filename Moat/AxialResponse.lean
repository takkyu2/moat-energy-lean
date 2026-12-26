module

public import Moat.AxialFocus
public import Moat.ValveSpatial

/-! # Effective response of the two kinds of auxiliary modes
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
theorem list_response (F : J → Space I (Site L) → ℂ) (ha : 0 < a)
    (Z : Finset (Site L)) (d : ℝ) (m : I) (g : Site L → ℝ) (x : Site L)
    (v : Wave (Space I (Site L))) :
    ∑ j, response F ha (Moat.lower (port d m (list Z g) x j) v) =
      ∑ y, Valve.square (window Z) x y * response F ha (Moat.lower (field d m g y) v) := by
  let U := resolve F ha ∘ₗ action d m v
  simp only [response_eq,Valve.charge,localMass,mul_add,sum_add_distrib,mul_left_comm _ a,←mul_sum]
  refine congrArg₂ (· + ·) (congrArg (a * ·) ?_) ?_
  · exact twice Z g x U
  simp_rw [mul_sum]
  rw [sum_comm]
  conv => rhs;rw [sum_comm]
  exact sum_congr rfl fun i _ => twice Z g x (Moat.lower (F i) ∘ₗ U)

theorem narrow_response (h : Frame r (pieces L r)) (hb : 0 ≤ b) (hd : extent b*r ≤ 1/2)
    (hl : 1 ≤ r*L) (hg : ∀ k, g k ≠ 0 → gap k i ≤ b*r)
    (F : J → Space I (Site L) → ℂ) (ha : 0 < a) (d : ℝ) (m : I) (x : Site L)
    (v : Wave (Space I (Site L))) :
    response F ha (Moat.lower (field d m g x) v) ≤
      fee b * ∑ y, window (pieces L r) y x * response F ha (Moat.lower (field d m g y) v) := by
  let U := resolve F ha ∘ₗ action d m v
  simp only [response_eq,Valve.charge,localMass,mul_add,sum_add_distrib,
    mul_left_comm _ a,←mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (focus h hb hd hl hg x U) ha.le) ?_
  simp_rw [mul_sum]
  conv => rhs;rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [←mul_sum]
  exact focus h hb hd hl hg x (Moat.lower (F j) ∘ₗ U)

end Axial
end Moat
