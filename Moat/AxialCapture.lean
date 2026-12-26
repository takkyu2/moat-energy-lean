module

public import Moat.AxialRead

/-! # Lower bound on the scalar pairing of the concrete first record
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
variable {K : Type} [Fintype K] {A₀ : Site L → K → Space I (Site L) → ℂ}
    {B₀ : Site L → Space I (Site L) → ℂ}
variable {e : Bool → Site L → ℝ} {Q : J → Site L → ℝ}
    {i₀ i₁ i₂ i₃ : I} {ψ : Wave (Site L)} {β : ℝ}
variable {Q₀ : Bool → J → Site L → ℝ}
local notation "𝒵" => pieces L r
local notation "𝒯" => clip (pieces L r) θ t
local notation "𝒢" => field d i₀ (core (L:=L) θ t)
local notation "ℋ" => extra d i₁ i₂ s (parts (pieces L r) e) (bothAxes Q₀)
local notation "𝒜" => port d i₀ (clip (pieces L r) θ t)
open Moat.Dual
variable [Nonempty I] {p₀ : Bool × K → Site L → ℝ}
    {E : Type} [Fintype E] {e₀ : E → Site L → ℝ}
def penalty (b s : ℝ) (e : Bool → Site L → ℝ) (Q : J → Site L → ℝ)
    (ψ : Wave (Site L)) :=
  (20000000^4 * ∑ o, Spectral.mass ψ (e o)) +
  s^2 * (fee b * (20000000^4 * ∑ j, Spectral.mass ψ (Q j)))

theorem capture (h : Frame r 𝒵) (hr : 28*r ≤ 1/4) (hb : 0 ≤ b)
    (hu : extent b*r ≤ 1/2) (hl : 1 ≤ r*L) (hq : Narrow (b*r) (bothAxes Q₀))
    (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4) (ht : t ≤ 1/4)
    (hd : 1 < d) (hp : Palette i₀ i₁ i₂ i₃)
    (hf : Mirror.fee I d * (area (core (L:=L) θ t)/volume L) ≤ c)
    (hc : 0 < c) (hx : 0 < X^4) (hc' : c ≤ X^4)
    (P : ℝ) (e : Bool → Site L → ℝ) (hv : ‖ψ‖ = 1) :
    3*Spectral.mass ψ (core θ t) ≤
      4*readout d (prime d X P i₀ i₁ i₂ i₃ 𝒯 (parts 𝒵 e) Q₀ (core θ t) hx hc)
        (core θ t) (core θ t) ψ +
      volume L * (X^4+12*c) + 4*penalty b (X*P) e (bothAxes Q₀) ψ := by
  have hm := loss (s:=X*P) (e:=e) h hr hb hu hl hq hθ hθ' ht hx
    (seed_size hd hf i₀) hc' hp.left hp.right (record I d ψ)
  have he := sum_le_sum (s:=univ) fun y _ =>
    one hd hp hf hc hx P 𝒯 (parts 𝒵 e) Q₀ y ψ
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,card_site,nsmul_eq_mul,
    Nat.cast_pow,←localMass,field_mass hd,preserve I hd,hv,one_pow] at he
  simp only [drift,field_mass hd,preserve I hd,hv,one_pow] at hm
  rw [readout_eq,penalty]
  unfold volume at *
  linarith only [he,hm]

end Axial
end Moat
