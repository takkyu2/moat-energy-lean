module

public import Moat.AxialDrift

/-! # The response deficit of the actual receiver, averaged in space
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
theorem loss (h : Frame r 𝒵) (hr : 28*r ≤ 1/4) (hb : 0 ≤ b)
    (hd : extent b*r ≤ 1/2) (hl : 1 ≤ r*L) (hq : Narrow (b*r) (bothAxes Q₀))
    (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4) (ht : t ≤ 1/4)
    (ha : 0 < a) (hf : ∀ y, weight (𝒢 y) ≤ c) (hc : c ≤ a)
    (hs : i₀ ≠ i₁) (hu : i₀ ≠ i₂)
    (v : Wave (Space I (Site L))) :
    4*(∑ y, defect (𝒜 y) (ℋ y) ha (Moat.lower (𝒢 y) v)) ≤
      volume L * ((a+4*c)*‖v‖^2) + localMass 𝒢 v +
        4*drift b s d i₁ i₂ e (bothAxes Q₀) v := by
  have h₀ : r ≤ 1/42 := by linarith
  have hp := mesh h h₀ hl
  have hj := sum_le_sum (s:=univ) fun y _ => defect_le
    (apart_extra hs hu d s 𝒯 (parts 𝒵 e) Q₀ y) ha (Moat.lower (𝒢 y) v)
  simp only [main_response h hr hθ hθ' ht,sum_add_distrib,←mul_sum] at hj
  have hm := mean_tangent hp.toKernel 𝒢 ha hf hc v
  rw [card_site,Nat.cast_pow] at hm
  have he := extras h h₀ hb hd hl hq ha (fun y => (hf y).trans hc) s d i₁ i₂ e v
  unfold bin at he hj
  unfold volume
  linarith only [hj,hm,he]

end Axial
end Moat
