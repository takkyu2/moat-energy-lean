module

public import Moat.AxialLoss

/-! # Reading the summed axis signal through a private seed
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
def readout (d : ℝ) (T : Bool → Mirror.Test I L) (f g : Site L → ℝ)
    (ψ : Wave (Site L)) := ∑ o, Record.P ψ (tag d (T o)) f g

omit [Nonempty I] in
theorem readout_eq (d : ℝ) (T : Bool → Mirror.Test I L) (f g : Site L → ℝ)
    (ψ : Wave (Site L)) :
    readout d T f g ψ =
      ∑ x, (⟪∑ o, T o x (record I d ψ),
        record I d (Moat.lower (packet g x) (Moat.lower (packet f x) ψ))⟫_ℂ).re := by
  simp only [readout,Record.P,bill_rank,tag,dyed,compress_inner,sum_inner,Complex.re_sum]
  exact sum_comm

theorem field_mass (hd : 1 < d) (m : I) (f : Site L → ℝ) (ψ : Wave (Site L)) :
    localMass (field d m f) (record I d ψ) = Spectral.mass ψ f := by
  simp only [localMass,field,private_lower hd,preserve I hd,packet_mass]

theorem one (hd : 1 < d) (hp : Palette i₀ i₁ i₂ i₃)
    (hf : Mirror.fee I d * (area f/volume L) ≤ c) (hc : 0 < c) (hx : 0 < X^4)
    (P : ℝ) (p₀ : Bool × K → Site L → ℝ) (e₀ : E → Site L → ℝ)
    (Q₀ : Bool → J → Site L → ℝ) (y : Site L) (ψ : Wave (Site L)) :
    ‖Moat.lower (field d i₀ f y) (record I d ψ)‖^2 ≤
      (⟪∑ o, prime d X P i₀ i₁ i₂ i₃ p₀ e₀ Q₀ f hx hc o y (record I d ψ),
        record I d (Moat.lower (packet f y) (Moat.lower (packet f y) ψ))⟫_ℂ).re +
      defect (port d i₀ p₀ y) (extra d i₁ i₂ (X*P) e₀ (bothAxes Q₀) y) hx
        (Moat.lower (field d i₀ f y) (record I d ψ)) +
      2*c*‖record I d ψ‖^2 := by
  have hm := apart_extra hp.left hp.right d (X*P) p₀ e₀ Q₀ y
  have hn := apart_extra hp.first hp.second d (X*P) (fun _ : Unit => f) e₀ Q₀ y
  have hv := seed_signal (passive hm hx (fun _ => Mirror.separate hp.seed d _ _)
    (hn ())) hc (record I d ψ)
  have hu := seed_size hd hf i₃ y
  simp only [private_lower hd] at hv
  simp only [field,private_lower hd,Valve.defect,prime,view_sum,Valve.gate,seat,start,
    LinearMap.comp_apply] at *
  linarith only [hv,mul_le_mul_of_nonneg_right hu (sq_nonneg ‖record I d ψ‖)]

end Axial
end Moat
