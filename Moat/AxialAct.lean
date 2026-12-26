module

public import Moat.AxialMesh

/-! # Exact localization of the action of a packet through any linear map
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

def block (Z : Finset (Site L)) (f : Site L → ℝ) (i k : Site L) :=
  f k*entry Z i k

theorem composition (Z : Finset (Site L)) (f : Site L → ℝ) (i x : Site L) :
    packet (block Z f i) x = ∑ y, packet (entry Z i) x y • packet f y := by
  funext z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have he (y : Site L) : packet (entry Z i) x y * packet f y z =
      ∑ k, ((f k:ℂ)*conj (plane k z))*(packet (entry Z i) x y*plane k y) := by
    conv => lhs; rhs; unfold Spectral.packet
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [sum_comm,packet]
  simp only [block,Complex.ofReal_mul,←mul_sum,Screen.packet_plane]
  exact sum_congr rfl fun _ _ => by ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem once (Z : Finset (Site L)) (f : Site L → ℝ) (x : Site L)
    (U : (Site L → ℂ) →ₗ[ℂ] E) :
    ∑ i, ‖U (packet (block Z f i) x)‖^2 =
      ∑ y, window Z x y*‖U (packet f y)‖^2 := by
  simp_rw [composition,map_sum,map_smul]
  exact localized Z x (fun y => U (packet f y))

theorem twice (Z : Finset (Site L)) (f : Site L → ℝ) (x : Site L)
    (U : (Site L → ℂ) →ₗ[ℂ] E) :
    ∑ i, ‖U (packet (list Z f i) x)‖^2 =
      ∑ y, Valve.square (window Z) x y*‖U (packet f y)‖^2 := by
  have he (i j : Site L) : list Z f (i,j) = block Z (block Z f i) j :=
    funext fun k => (mul_assoc _ _ _).symm
  rw [Fintype.sum_prod_type]
  simp_rw [he,once]
  rw [sum_comm]
  simp_rw [←mul_sum,once,Valve.square,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end Axial
end Moat
