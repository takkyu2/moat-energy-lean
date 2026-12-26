module

public import Moat.SillReturn

/-! # An exact scalar identity for the two radial channels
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
open Moat.Mirror Moat.Record Moat.Dual Moat.Receiver
variable {I K : Type} [Fintype I] [Fintype K] [Nonempty I]
    {V : Site L → Bool × K → Op I (Site L)}
    {p₀ : Bool × K → Site L → ℝ} {v : Bool → K → Site L → ℝ}
    {ψ : Wave (Site L)}

def target (σ : Site L → ℝ) (a : ℝ) (f : Site L → ℝ)
    (T : Bool → Mirror.Test I L) (ψ : Wave (Site L)) :=
  ∑ o, P ψ (Sieve.mask σ (tag a (T o))) f f

theorem one_axis (hα : 0 < α) (Z Y W : Finset (Site L)) (μ g₀ f : Site L → ℝ)
    (U : Bool → Site L → ℝ) (hm : cut (shell L t) m = f) (o : Bool)
    (T : Tag L) (ψ : Wave (Site L)) :
    bill (Spectral.atom ψ T)
      (fun k q => gate Z Y W (k+q) * (Ray.weighted μ (fun x => g₀ x*f x) (U o) k * f q)) +
      2*∑ j, P ψ T (pay α Y W μ g₀ f U o j) (Cutback.restrict t (send α Z Y m) o j) =
    P ψ (Sieve.mask (gate Z Y W) T) f f := by
  simp only [P,bill,rank,Sieve.atom]
  rw [sum_comm (f:=fun j k => ∑ q, pay α Y W μ g₀ f U o j k *
    Cutback.restrict t (send α Z Y m) o j q * Spectral.atom ψ T k q),mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm (f:=fun j q => pay α Y W μ g₀ f U o j k *
    Cutback.restrict t (send α Z Y m) o j q * Spectral.atom ψ T k q),mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  simp_rw [mul_comm (pay α Y W μ g₀ f U o _ k) (Cutback.restrict t _ _ _ q)]
  rw [←sum_mul,←mul_assoc 2,←add_mul,swap hα Z Y W μ g₀ f U hm o k q]
  ring

theorem match_line (ha : 1 < a) (hα : 0 < α) (i : I) (Z Y W : Finset (Site L))
    (μ g₀ f : Site L → ℝ) (U : Bool → Site L → ℝ) (hm : cut (shell L t) m = f)
    (v : Bool → K → Site L → ℝ) (V : Site L → Bool × K → Op I (Site L)) (ψ : Wave (Site L)) :
    Sieve.near (gate Z Y W) a μ (fun x => g₀ x*f x) f U (give a i v V) ψ +
      2*Receiver.line a (pay α Y W μ g₀ f U) V v (Cutback.restrict t (send α Z Y m)) ψ =
    target (gate Z Y W) a f (give a i v V) ψ := by
  rw [return_line ha i,Sieve.near,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun o _ => one_axis hα Z Y W μ g₀ f U hm o _ ψ

end Sill
end Moat
