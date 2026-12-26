module

public import Moat.BeaconScale
public import Moat.BeaconNear

/-! # Exact common return through the sharp low and high multipliers
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Beacon
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ascent Moat.Pane
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Cloud Moat.Axial Moat.Receiver Moat.Mirror
variable {x z H δ w m β u c b : ℝ} {N : ℕ} {ψ : Wave (Site L)} {Z : Finset (Site L)}
    {Q : Bool → J → Site L → ℝ} {e : Bool → Site L → ℝ}
    {θ : ℝ} {I : Type} [Fintype I] [Nonempty I] {i₀ i₁ i₂ i₃ : I}
open Moat.Dual Moat.LocalTest
variable {y : Site L} {o : Bool} {K : Type} [Fintype K]
    {V : Site L → Bool × K → Op I (Site L)} {P : Bool → K → Site L → ℝ}
    {E : Type} [Fintype E] {F : Bool × K → Site L → ℝ}
    {g : Site L → ℝ} {a s : ℝ}
variable {T U : Bool → Mirror.Test I L} {f σ h : Site L → ℝ}
    {Y W : Finset (Site L)} {S : Bool → Site L → ℝ} {ε : ℝ}
def mainTest (d : ℝ) (i : I) (Z : Finset (Site L)) (θ t : ℝ)
    (V : Site L → Bool × Label L → Op I (Site L)) :=
  Sill.give d i (groups (clip Z θ t)) V

def whole (d : ℝ) (i j : I) (Z : Finset (Site L)) (θ t u : ℝ)
    (V : Site L → Bool × Label L → Op I (Site L)) :=
  mainTest d i Z θ t V + Sill.give d j (extension Z θ t u) V

theorem route (hd : 1 < d) (hα : 0 < α)
    (hy : Frame (s/16) Y) (hu : u ≤ s/4) (hb : B*w ≤ s/4)
    (i j : I) (Z A D W : Finset (Site L)) (θ t : ℝ) (μ : Site L → ℝ)
    (V : Site L → Bool × Label L → Op I (Site L)) (ψ : Wave (Site L)) :
    let σ := Plateau.gate A D W
    let f := EdgeMask.arcPart L α B w
    let g := fun k => Tariff.band k*f k
    let H := Tariff.low (L:=L) α B w
    let F := Tariff.high α B w D W μ f
    let M := Sieve.near σ d μ g f H (mainTest d i Z θ t V) ψ
    let P := 2*Receiver.line d F V (Cutback.restrict u (Axial.mask Z Y θ s))
      (Cutback.restrict (B*w) (EdgeMask.beam α s Y A D)) ψ
    let R := Sill.give d j (extension Z θ t u) V
    M + P = Sill.target σ d f (whole d i j Z θ t u V) ψ - Sieve.near σ d μ g f H R ψ := by
  dsimp only
  rw [Axial.restrict_eq hy hu,←extend_clip Z θ t u]
  exact Sill.signal hd hα i j A D W μ Tariff.band _ (Tariff.low α B w)
    (EdgeMask.beam_cut hy hb α) (clip Z θ t) (extension Z θ t u) V ψ

omit [Nonempty I] in
theorem whole_bank (d x z : ℝ) (i j l n : I) (Z : Finset (Site L)) (θ t u β : ℝ)
    (Q : Bool → J → Site L → ℝ) (g : Site L → ℝ) (hx : 0 < x^4) (hm : 0 < m) :
    whole d i j Z θ t u (bank d x z i j l n (clip Z θ t) (parts Z (scarf θ t u β)) Q g hx hm) =
      prime d x z i j l n (clip Z θ t) (parts Z (scarf θ t u β)) Q g hx hm +
      supplement d x z i j l n Z θ t u β Q g hx hm := by
  rw [Sill.prime_eq]
  rfl

end Beacon
end Moat
