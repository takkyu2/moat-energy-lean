module

public import Moat.AxialAct

/-! # The private modes realize a spatially averaged quadratic form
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

def action (a : ℝ) (m : I) (v : Wave (Space I (Site L))) :
    (Site L → ℂ) →ₗ[ℂ] Wave (Space I (Site L)) where
  toFun := fun f => Moat.lower (privateMode a m f) v
  map_add' := by
    intro f g
    rw [←LinearMap.add_apply,←lower_add]
    congr 2
    funext p
    simp only [privateMode,Color.paint,Pi.add_apply]
    split_ifs <;> simp [add_div]
  map_smul' := by
    intro c f
    simp only [lower_apply,smul_sum,smul_smul,RingHom.id_apply]
    refine sum_congr rfl fun p _ => ?_
    simp only [privateMode,Color.paint,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> simp [mul_div_assoc]

def field (a : ℝ) (m : I) (f : Site L → ℝ) (y : Site L) :=
  privateMode a m (packet f y)

theorem mass (a : ℝ) (m : I) (Z : Finset (Site L)) (f : Site L → ℝ) (x : Site L)
    (v : Wave (Space I (Site L))) :
    localMass (port a m (list Z f) x) v =
      ∑ y, Valve.square (window Z) x y * ‖Moat.lower (field a m f y) v‖^2 :=
  twice Z f x (action a m v)

theorem exact_mass (h : Frame r Z) (a : ℝ) (m : I) (f : Site L → ℝ) (x : Site L)
    (v : Wave (Space I (Site L))) :
    localMass (port a m (list Z f) x) v =
      localMass (Valve.window (Valve.square (window Z) x) (field a m f)) v := by
  rw [mass,Valve.window_mass ((kernel h).squared.pos x)]

end Axial
end Moat
