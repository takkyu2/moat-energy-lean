module

public import Moat.AegisJoint

/-! # Signal loss summed over the mesh including the two new private colors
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

theorem loss (h : Frame u 𝒵) (hu : 28*u ≤ 1/4) (hb : 0 ≤ b)
    (he : Axial.extent b*u ≤ 1/2) (hl : 20 ≤ u*L) (hd : 1/(u*L) ≤ d)
    (hq : Axial.Narrow (b*u) (bothAxes Q)) (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4)
    (ht : t ≤ 1/4) (ha : 0 < a) (hf : ∀ y, Moat.weight (𝒢 y) ≤ c) (hc : c ≤ a)
    (hp : Colors i o j l m n)
    (s : ℝ) (e : Bool → Site L → ℝ) (S : Finset (Site L)) (v : Wave (Space I (Site L))) :
    4*(∑ y, Valve.defect (𝒜 y) (reserve d a r s o j m n (Axial.parts 𝒵 e) Q S y) ha
      (Moat.lower (𝒢 y) v)) ≤
      𝑉*((a+4*c)*‖v‖^2) + localMass 𝒢 v +
        4*(Axial.drift b s r o j e (bothAxes Q) v + a*price L d*localMass (twin r m n S) v) := by
  have h₀ : u ≤ 1/42 := by linarith
  have h₁ : 1 ≤ u*L := by linarith
  have hm := Axial.mesh h h₀ h₁
  have hj := sum_le_sum (s:=univ) fun y _ => Valve.defect_le
    (separated hp.left hp.right hp.mi hp.ni d a r s 𝒯 (Axial.parts 𝒵 e) Q S y)
    ha (Moat.lower (𝒢 y) v)
  have hs (y : Site L) (w : Wave (Space I (Site L))) :
      (∑ k, Valve.response (𝒜 y) ha
        (Moat.lower (reserve d a r s o j m n (Axial.parts 𝒵 e) Q S y k) w)) =
      (∑ k, Valve.response (𝒜 y) ha
        (Moat.lower (extra r o j s (Axial.parts 𝒵 e) (bothAxes Q) y k) w)) +
      ∑ k, Valve.response (𝒜 y) ha (Moat.lower (ward d a r m n S y k) w) := by
    rw [Fintype.sum_sum_type]
    rfl
  simp_rw [hs,Axial.main_response h hu hθ hθ' ht] at hj
  simp only [sum_add_distrib,←mul_sum] at hj
  have hg := Valve.mean_tangent hm.toKernel 𝒢 ha hf hc v
  rw [card_site,Nat.cast_pow] at hg
  have hx := Axial.extras h h₀ hb he h₁ hq ha (fun y => (hf y).trans hc) s r o j e v
  have hw := weighted_response h h₀ hl hd ha (fun y => (hf y).trans hc) (twin r m n S) v
  unfold Axial.bin at hx hw hj
  unfold ward at hj
  unfold volume
  linarith only [hj,hg,hx,hw]

theorem point (hr : 1 < r) (hp : Colors i o j l m n)
    (hf : fee I r * (area f/𝑉) ≤ c) (hc : 0 < c) (ha : 0 < a)
    (d s : ℝ) (P : Bool × K → Site L → ℝ) (e : E → Site L → ℝ)
    (Q : Bool → J → Site L → ℝ) (S : Finset (Site L)) (y : Site L) (ψ : Wave (Site L)) :
    ‖Moat.lower (Axial.field r i f y) (record I r ψ)‖^2 ≤
      (⟪∑ v, front d r s i o j l m n P e Q f S ha hc v y (record I r ψ),
        record I r (Moat.lower (packet f y) (Moat.lower (packet f y) ψ))⟫_ℂ).re +
      Valve.defect (port r i P y) (reserve d a r s o j m n e Q S y) ha
        (Moat.lower (Axial.field r i f y) (record I r ψ)) +
      2*c*‖record I r ψ‖^2 := by
  have hm := separated hp.left hp.right hp.mi hp.ni d a r s P e Q S y
  have hn := separated hp.first hp.second hp.ml hp.nl d a r s (fun _ : Unit => f) e Q S y
  have hv := Valve.seed_signal (Valve.passive hm ha (fun _ => Mirror.separate hp.seed r _ _)
    (hn ())) hc (record I r ψ)
  have hu := seed_size hr hf l y
  simp only [private_lower hr] at hv
  simp only [Axial.field,private_lower hr,Valve.defect,front,view_sum,Valve.gate,base,start,
    LinearMap.comp_apply] at *
  linarith only [hv,mul_le_mul_of_nonneg_right hu (sq_nonneg ‖record I r ψ‖)]

end Aegis
end Moat
