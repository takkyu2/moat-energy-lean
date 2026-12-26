module

public import Moat.TrayMatrix
public import Moat.TrayDirect
public import Moat.SillSignal
public import Moat.TariffPay

/-! # Smoothing just the reflected packet and the total filter preserves exact cancellation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Vane

open Moat.Chords Moat.Shear Moat.Spectral Moat.Sill Moat.Plateau Moat.Aperture
variable {L : ℕ} [NeZero L] {Z Y W X : Finset (Site L)}
  {k l v q p i j : Site L} {α η A C B d t r a w u s ε b δ e ρ σ : ℝ} {n : ℕ}
  {o : Bool} {m f h g₀ μ : Site L → ℝ} {U : Bool → Site L → ℝ}
local notation "𝒴" => disk L r
local notation "𝒲" => disk L (r+16*s)
local notation "𝒳" => Cloud.part L u
local notation "𝑉" => volume L

def window (X : Finset (Site L)) (n : ℕ) (Z Y W : Finset (Site L)) :=
  Tray.level X (Plateau.gate Z Y W) n

def reflected (α : ℝ) (Y W : Finset (Site L)) (o : Bool) (k j : Site L) :=
  takeIn α Y W (fun _ => 1) o j k

def receive (X : Finset (Site L)) (n : ℕ) (α : ℝ) (Y W : Finset (Site L))
    (μ g₀ f : Site L → ℝ) (U : Bool → Site L → ℝ) (o : Bool) (j k : Site L) :=
  (f k*rest μ g₀ U o k)*Tray.run X (reflected α Y W o) n k j

theorem cancel (hα : 0 < α) (X : Finset (Site L)) (n : ℕ) (Z Y W : Finset (Site L))
    (f : Site L → ℝ) (o : Bool) (q k : Site L) :
    2*(∑ j, send α Z Y f o j q * Tray.run X (reflected α Y W o) n k j) =
      window X n Z Y W (q+k) * f q := by
  simp only [window,Tray.integrate,Tray.expand,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have he := Sill.cancel hα Z Y W f (fun _ => 1) o q (k+t)
  rw [mul_one,←add_assoc] at he
  simp only [reflected,mul_left_comm (send α Z Y f o _ q) (Tray.distribution X n t),
    mul_left_comm (2:ℝ) (Tray.distribution X n t),←mul_sum,he]
  ring

theorem swap (hα : 0 < α) (X : Finset (Site L)) (n : ℕ) (Z Y W : Finset (Site L))
    (μ g₀ f : Site L → ℝ) (U : Bool → Site L → ℝ) (o : Bool) (k q : Site L) :
    window X n Z Y W (k+q) * (Ray.weighted μ (fun x => g₀ x*f x) (U o) k * f q) +
      2*(∑ j, send α Z Y f o j q * receive X n α Y W μ g₀ f U o j k) =
      window X n Z Y W (k+q) * (f k*f q) := by
  simp only [receive,mul_left_comm (send α Z Y f o _ q) (f k*rest μ g₀ U o k),←mul_sum]
  rw [mul_left_comm 2 (f k*rest μ g₀ U o k),cancel hα,add_comm q k,rest,Ray.weighted,Ray.weighted]
  ring

end Vane
end Moat
