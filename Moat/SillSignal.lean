module

public import Moat.SillMatch

/-! # The same test after extending the tip in an independent color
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

omit [Nonempty I] in
theorem atom_add (a : ℝ) (T U : Mirror.Test I L) (ψ : Wave (Site L)) (k q : Site L) :
    Spectral.atom ψ (tag a (T+U)) k q =
      Spectral.atom ψ (tag a T) k q + Spectral.atom ψ (tag a U) k q := by
  simp only [Spectral.atom,tag,compress,LinearMap.comp_apply,Pi.add_apply,LinearMap.add_apply,
    map_add,inner_add_left,Complex.add_re,sum_add_distrib]

omit [Nonempty I] in
theorem target_add (σ : Site L → ℝ) (a : ℝ) (T T' : Bool → Mirror.Test I L)
    (f : Site L → ℝ) (ψ : Wave (Site L)) :
    target σ a f (T+T') ψ = target σ a f T ψ + target σ a f T' ψ := by
  simp only [target,P,bill,Sieve.atom,Pi.add_apply,atom_add,mul_add,sum_add_distrib]

omit [Nonempty I] in
theorem line_add (a : ℝ) (F : Bool → J → Site L → ℝ)
    (V : Site L → Bool × K → Op I (Site L)) (v v' : Bool → K → Site L → ℝ)
    (w : Bool → J → Site L → ℝ) (ψ : Wave (Site L)) :
    Receiver.line a F V (v+v') w ψ =
      Receiver.line a F V v w ψ + Receiver.line a F V v' w ψ := by
  have plus (f g : Site L → ℝ) (x : Site L) : Spectral.packet (f+g) x =
      Spectral.packet f x + Spectral.packet g x := by
    funext y
    simp only [Spectral.packet,Pi.add_apply,Complex.ofReal_add,add_mul,sum_add_distrib]
  simp only [Receiver.line,Pi.add_apply,plus,lower_add,LinearMap.add_apply,map_add,inner_add_right,
    Complex.add_re,sum_add_distrib]

theorem signal (ha : 1 < a) (hα : 0 < α) (i e : I) (Z Y W : Finset (Site L))
    (μ g₀ f : Site L → ℝ) (U : Bool → Site L → ℝ) (hm : cut (shell L t) m = f)
    (p₀ : Bool × K → Site L → ℝ) (v : Bool → K → Site L → ℝ)
    (V : Site L → Bool × K → Op I (Site L)) (ψ : Wave (Site L)) :
    let σ := gate Z Y W
    let T := give a i (groups p₀) V
    let R := give a e v V
    let c := fun x => g₀ x*f x
    Sieve.near σ a μ c f U T ψ + 2*Receiver.line a (pay α Y W μ g₀ f U) V
      (groups p₀+v) (Cutback.restrict t (send α Z Y m)) ψ =
      target σ a f (T+R) ψ - Sieve.near σ a μ c f U R ψ := by
  dsimp only
  rw [line_add,target_add,←match_line ha hα i _ _ _ _ _ _ _ hm,
    ←match_line ha hα e _ _ _ _ _ _ _ hm]
  ring

end Sill
end Moat
