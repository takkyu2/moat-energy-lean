module

public import Moat.VaneSplit

/-! # Two-channel signal with an independent smooth radial truncation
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

open Moat.Mirror Moat.Record Moat.Dual Moat.Receiver
variable {I K : Type} [Fintype I] [Fintype K] [Nonempty I] {ψ : Wave (Site L)}

theorem one_axis (hα : 0 < α) (X : Finset (Site L)) (n : ℕ) (Z Y W : Finset (Site L))
    (μ g₀ f : Site L → ℝ) (U : Bool → Site L → ℝ) (o : Bool)
    (T : Tag L) (ψ : Wave (Site L)) :
    bill (Spectral.atom ψ T)
      (fun k q => window X n Z Y W (k+q) * (Ray.weighted μ (fun x => g₀ x*f x) (U o) k * f q)) +
      2*∑ j, P ψ T (receive X n α Y W μ g₀ f U o j) (send α Z Y f o j) =
    P ψ (Sieve.mask (window X n Z Y W) T) f f := by
  simp only [P,bill,rank,Sieve.atom]
  rw [sum_comm (f:=fun j k => ∑ q, receive X n α Y W μ g₀ f U o j k *
    send α Z Y f o j q * Spectral.atom ψ T k q),mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm (f:=fun j q => receive X n α Y W μ g₀ f U o j k *
    send α Z Y f o j q * Spectral.atom ψ T k q),mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  simp_rw [mul_comm (receive X n α Y W μ g₀ f U o _ k) (send α Z Y f o _ q)]
  rw [←sum_mul,←mul_assoc 2,←add_mul,Vane.swap hα X n Z Y W μ g₀ f U o k q]
  ring

theorem match_line (ha : 1 < a) (hα : 0 < α) (i : I)
    (X : Finset (Site L)) (n : ℕ) (Z Y W : Finset (Site L))
    (μ g₀ f : Site L → ℝ) (U : Bool → Site L → ℝ)
    (v : Bool → K → Site L → ℝ) (V : Site L → Bool × K → Op I (Site L)) (ψ : Wave (Site L)) :
    Sieve.near (window X n Z Y W) a μ (fun x => g₀ x*f x) f U (give a i v V) ψ +
      2*Receiver.line a (receive X n α Y W μ g₀ f U) V v (send α Z Y f) ψ =
    Sill.target (window X n Z Y W) a f (give a i v V) ψ := by
  rw [return_line ha i,Sieve.near,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun o _ => Vane.one_axis hα X n Z Y W μ g₀ f U o _ ψ

theorem signal (ha : 1 < a) (hα : 0 < α) (i e : I)
    (X : Finset (Site L)) (n : ℕ) (Z Y W : Finset (Site L))
    (μ g₀ f : Site L → ℝ) (U : Bool → Site L → ℝ)
    (p₀ : Bool × K → Site L → ℝ) (v : Bool → K → Site L → ℝ)
    (V : Site L → Bool × K → Op I (Site L)) (ψ : Wave (Site L)) :
    let χ := window X n Z Y W
    let T := give a i (groups p₀) V
    let R := give a e v V
    let c := fun x => g₀ x*f x
    Sieve.near χ a μ c f U T ψ + 2*Receiver.line a (receive X n α Y W μ g₀ f U) V
      (groups p₀+v) (send α Z Y f) ψ =
      Sill.target χ a f (T+R) ψ - Sieve.near χ a μ c f U R ψ := by
  dsimp only
  rw [line_add,target_add,←Vane.match_line ha hα i X n Z Y W μ g₀ f U,
    ←Vane.match_line ha hα e X n Z Y W μ g₀ f U]
  ring

end Vane
end Moat
