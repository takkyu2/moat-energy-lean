module

public import Moat.OnyxField

/-! # Commutation of the low test with the private packet annihilators
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Onyx
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral Moat.Pane Moat.Axial
open Moat.Receiver Moat.Mirror Moat.Sieve
variable {L N : ℕ} [NeZero L] {I : Type} [Fintype I] [Nonempty I] {i : I}
    {x y z k l p q : Site L} {r t s θ α d a b R D : ℝ} {Z Y W : Finset (Site L)}
    {f g σ : Site L → ℝ} {o : Bool} {ψ : Wave (Site L)}
    {T : Mirror.Test I L} {V : Site L → Bool × Label L → Op I (Site L)}
local notation "𝑉" => volume L
local notation "𝒘" => record I d ψ
local notation "𝛘" => Screen.χ W s
local notation "𝒫" => Axial.clip Z θ t
local notation "𝑿" => Wave (Space I (Site L))


def line (d a : ℝ) (V : Site L → Bool × Label L → Op I (Site L))
    (ψ : Wave (Site L)) (o : Bool) (x : Site L) (j : Label L) :=
  ((2*a:ℝ):ℂ) • V x (o,j) (record I d ψ)

def carrier (d θ t : ℝ) (σ : Site L → ℝ) (T : Mirror.Test I L)
    (ψ : Wave (Site L)) (o : Bool) :=
  signal d (cap θ t o) σ T ψ

def err (d a θ t : ℝ) (Z : Finset (Site L)) (σ : Site L → ℝ) (T : Mirror.Test I L)
    (V : Site L → Bool × Label L → Op I (Site L)) (ψ : Wave (Site L)) (o : Bool) :=
  Maple.residual Z (line d a V ψ o) (carrier d θ t σ T ψ o)

def commutes (d : ℝ) (i : I) (T : Mirror.Test I L) :=
  ∀ y (f : Site L → ℂ) v,
    Moat.lower (privateMode d i f) (T y v) = T y (Moat.lower (privateMode d i f) v)

theorem lower_seed (hd : 1 < d) (hT : commutes d i T) (f σ : Site L → ℝ)
    (x : Site L) (ψ : Wave (Site L)) :
    Moat.lower (privateMode d i (packet f x))
      (filterTest σ T x (record I d ψ)) = signal d f σ T ψ x := by
  simp only [signal,legs,filter_apply,Sieve.smooth,map_sum,map_smul,hT _ _ _,private_lower hd]

theorem port_eq (hd : 1 < d) (hT : commutes d i T) (x : Site L) (o : Bool)
    (j : Label L) :
    Moat.lower (Receiver.port d i 𝒫 x (o,j)) (filterTest σ T x 𝒘) =
      Maple.smear σ T x (Sieve.smooth (Axial.pair Z j) (legs I d (cap θ t o) ψ) x) := by
  rw [Receiver.port,lower_seed hd hT,Onyx.window]
  rfl

theorem transfer (hd : 1 < d) (hT : commutes d i T) (a θ t : ℝ) (Z : Finset (Site L))
    (V : Site L → Bool × Label L → Op I (Site L)) (σ : Site L → ℝ) (ψ : Wave (Site L))
    (o : Bool) :
    (∑ x, ∑ j, ‖Maple.smear σ T x
      (Sieve.smooth (Axial.pair Z j) (legs I d (cap θ t o) ψ) x) - line d a V ψ o x j‖^2) ≤
    Olive.distance d a i (Axial.clip Z θ t) (filterTest σ T) V ψ := by
  unfold Olive.distance
  apply sum_le_sum
  intro x _
  conv => rhs; rw [Fintype.sum_prod_type]
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ o))
  exact le_of_eq (sum_congr rfl fun j _ => by rw [port_eq hd hT];rfl)

end Onyx
end Moat
