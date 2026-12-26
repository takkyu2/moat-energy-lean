module

public import Moat.Sill

/-! # Exactly reciprocal weights on each disk label
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sill
open Moat.Chords Moat.Shear Moat.Spectral Moat.Plateau
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
variable {o : Bool} {i j : Site L} {w a u R H : ℝ}
local notation "𝒴" => Aperture.disk L r
local notation "𝒲" => Aperture.disk L (r+16*s)
variable {m f h g₀ μ : Site L → ℝ} {U : Bool → Site L → ℝ}

def send (α : ℝ) (Z Y : Finset (Site L)) (m : Site L → ℝ) (o : Bool) (j k : Site L) : ℝ :=
  (root α o j / 2 * m k) * front Z Y j k

def takeIn (α : ℝ) (Y W : Finset (Site L)) (m : Site L → ℝ) (o : Bool) (j k : Site L) : ℝ :=
  m k / root α o j * back Y W j k

theorem cancel (hα : 0 < α) (Z Y W : Finset (Site L)) (m f : Site L → ℝ) (o : Bool) (k q : Site L) :
    2*(∑ j, send α Z Y m o j k * takeIn α Y W f o j q) =
      gate Z Y W (k+q)*m k*f q := by
  rw [split_exact,mul_sum,sum_mul,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have := root_pos hα o j
  rw [send,takeIn]
  field_simp

def rest (μ g₀ : Site L → ℝ) (U : Bool → Site L → ℝ) (o : Bool) (k : Site L) :=
  1 - Ray.weighted μ g₀ (U o) k

def pay (α : ℝ) (Y W : Finset (Site L)) (μ g₀ m : Site L → ℝ) (U : Bool → Site L → ℝ)
    (o : Bool) := takeIn α Y W (fun k => m k * rest μ g₀ U o k) o

theorem swap (hα : 0 < α) (Z Y W : Finset (Site L)) (μ g₀ f : Site L → ℝ)
    (U : Bool → Site L → ℝ) (hm : cut (shell L t) m = f) (o : Bool) (k q : Site L) :
    gate Z Y W (k+q) * (Ray.weighted μ (fun x => g₀ x*f x) (U o) k * f q) +
      2*(∑ j, Cutback.restrict t (send α Z Y m) o j q * pay α Y W μ g₀ f U o j k) =
      gate Z Y W (k+q) * (f k*f q) := by
  have he (j : Site L) :
      Cutback.restrict t (send α Z Y m) o j q = send α Z Y f o j q := by
    rw [←hm,Cutback.restrict,cut,send,send,cut]
    split <;> simp
  simp_rw [he]
  unfold pay
  rw [cancel hα,add_comm q k,rest,Ray.weighted,Ray.weighted]
  ring

end Sill
end Moat
