module

public import Moat.AegisLoss

/-! # The protected record still detects the axial mass
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aegis

open Moat.Cloud Moat.Pane Moat.Mirror Moat.Spectral Moat.Receiver Moat.LocalTest
variable {L : ℕ} [NeZero L] {S : Finset (Site L)}
  {I J K E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype E]
  {i o j l m n : I} {a b c r d s θ t u : ℝ} {ψ : Wave (Site L)}
  {P : Bool × K → Site L → ℝ} {Q : Bool → J → Site L → ℝ}
  {e : E → Site L → ℝ} {f : Site L → ℝ}
  {G : Site L → Space I (Site L) → ℂ}
local notation "𝑉" => volume L

variable [Nonempty I]
local notation "𝒵" => pieces L u
local notation "𝒯" => Axial.clip (pieces L u) θ t
local notation "𝒢" => Axial.field r i (Axial.core (L:=L) θ t)
local notation "𝒜" => port r i (Axial.clip (pieces L u) θ t)

theorem twin_mass (hr : 1 < r) (m n : I) (S : Finset (Site L)) (ψ : Wave (Site L)) :
    localMass (twin r m n S) (record I r ψ) = Spectral.occ ψ (univ \ S) := by
  simp only [localMass,twin_lower hr,preserve I hr,high_mass]

theorem capture (h : Frame u 𝒵) (hu : 28*u ≤ 1/4) (hb : 0 ≤ b)
    (he : Axial.extent b*u ≤ 1/2) (hl : 20 ≤ u*L) (hd : 1/(u*L) ≤ d)
    (hq : Axial.Narrow (b*u) (bothAxes Q)) (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4)
    (ht : t ≤ 1/4) (hr : 1 < r) (hp : Colors i o j l m n)
    (hf : fee I r * (area (Axial.core (L:=L) θ t)/𝑉) ≤ c)
    (hc : 0 < c) (ha : 0 < a) (hc' : c ≤ a)
    (s : ℝ) (e : Bool → Site L → ℝ) (S : Finset (Site L)) (hv : ‖ψ‖ = 1) :
    3*Spectral.mass ψ (Axial.core θ t) ≤
      4*Axial.readout r (front d r s i o j l m n 𝒯 (Axial.parts 𝒵 e) Q
        (Axial.core θ t) S ha hc) (Axial.core θ t) (Axial.core θ t) ψ +
      𝑉*(a+12*c) + 4*(Axial.penalty b s e (bothAxes Q) ψ +
        a*price L d*Spectral.occ ψ (univ \ S)) := by
  have hm := loss h hu hb he hl hd hq hθ hθ' ht ha (seed_size hr hf i) hc'
    hp s e S (record I r ψ)
  have hn := sum_le_sum (s:=univ) fun y _ =>
    point hr hp hf hc ha d s 𝒯 (Axial.parts 𝒵 e) Q S y ψ
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,card_site,nsmul_eq_mul,
    Nat.cast_pow,←localMass,Axial.field_mass hr,preserve I hr,hv,one_pow] at hn
  simp only [Axial.drift,Axial.field_mass hr,preserve I hr,hv,one_pow,twin_mass hr] at hm
  rw [Axial.readout_eq,Axial.penalty]
  unfold volume at *
  linarith only [hn,hm]

end Aegis
end Moat
