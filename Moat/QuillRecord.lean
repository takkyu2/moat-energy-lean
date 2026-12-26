module

public import Moat.QuillError
public import Moat.AegisPhysical

/-! # Scalar cost of the physical sampler including its two local moments
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Quill

open Moat.Chords Moat.Shear Moat.Compass Moat.Vane Moat.Spectral
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]
    {Z : Finset (Site L)} {a b c h r D : ℝ} {k p q v : Site L}
local notation "𝑉" => volume L

variable {z : Size} {f : Site L → ℝ} {o : Bool}
local notation "𝒳" => Cloud.part L z.u
local notation "𝒴" => Aperture.disk L z.p
local notation "𝒲" => Aperture.disk L (z.p+16*z.s)
local notation "𝜇" => Tray.distribution (Cloud.part L z.u) 8
local notation "𝑯" => Tariff.low (2*z.α) z.B z.w
local notation "𝑸" => Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8) f
local notation "𝝌" => Vane.window (Cloud.part L z.u) 8 Z (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s))
local notation "𝝃" => Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ)
local notation "𝒮" => Spectral.edges L (16*z.δ^2) z.h₀

variable {F : Bool → J → Site L → ℝ} {m : Site L → ℝ} {A C : ℝ}
local notation "𝕊" => Sill.send (2*z.α) Z (Aperture.disk L z.p) m
local notation "𝕄" => Patchwork.couple F (Sill.send (2*z.α) Z (Aperture.disk L z.p) m)
local notation "𝕎" => Tray.run (Cloud.part L z.u)
    (Receiver.fold (Patchwork.lift (2*z.α) C (Patchwork.couple F (Sill.send (2*z.α) Z (Aperture.disk L z.p) m)))) 8
local notation "𝔽" => Receiver.byAxis J (Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8) f)
local notation "𝔪" => (fun k p : Site L => -(Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) k *
    Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) p))

open Moat.Mirror
variable {ψ : Wave (Site L)} {U : Bool → Mirror.Test I L} {V : Site L → Bool × J → Op I (Site L)}
    {β Y : ℝ}

open Moat.Aegis Moat.Receiver
variable [Nonempty I]
    {E H : Type} [Fintype E] [Fintype H]
    {P : Bool × J → Site L → ℝ} {e₀ : E → Site L → ℝ}
    {Q : Bool → H → Site L → ℝ} {f₀ : Site L → ℝ}
    {i j l i₀ j₀ l₀ : I} {g₀ K t d : ℝ} {h₀ : 0 < g₀} {hc : 0 < c}
    {S : Finset (Site L)}
local notation "𝔘" => Aegis.front d r t i i₀ j l j₀ l₀ P e₀ Q f₀ S h₀ hc
local notation "𝔙" => Aegis.rear d r t i i₀ j l j₀ l₀ P e₀ Q f₀ S h₀ hc

def overlapCost (d : ℝ) (S : Finset (Site L)) (ψ : Wave (Site L)) :=
  (102*d*L)^2*Spectral.occ ψ (univ \ S)

def accounts (g₀ t d : ℝ) (P : Bool × J → Site L → ℝ) (e₀ : E → Site L → ℝ)
    (Q : Bool → H → Site L → ℝ) (S : Finset (Site L)) (ψ : Wave (Site L)) :=
  (g₀*𝑉 + (∑ k, Spectral.mass ψ (P k)) +
    (((∑ k, Spectral.mass ψ (e₀ k)) + t^2*∑ k, Spectral.mass ψ (bothAxes Q k)) +
      g₀*overlapCost d S ψ))/(4*g₀)

theorem record_cost (hr : 1 < r) (hp : Colors i i₀ j l j₀ l₀)
    (hP : Receiver.disjoint P) (ht : Mirror.fee I r * (area f₀/𝑉) ≤ c)
    (hd : 0 < d) (hl : 1 ≤ d*L) (hv : ‖ψ‖ = 1)
    (ha : 0 ≤ a) (hh : 0 < h) (hb : 0 ≤ b) (hD : 0 ≤ D)
    {u w : ℝ}
    (hk : 0 ≤ K) (h₁ : r*((1+a*w^2)/𝑉*β) ≤ K)
    (h₂ : r^2*((2/𝑉)*(u*Y))+Quill.extra a r h D ≤ K*g₀) :
    r*((1+a*w^2)/𝑉 * (β*Ray.quota r 𝔘 ψ)) +
      r^2*((2/𝑉)*(u*(Y*Relay.energy r 𝔙 ψ))) + Flux.defect a r h d b D S 𝔘 𝔙 ψ ≤
    K*accounts g₀ t d P e₀ Q S ψ +
      tails a r h g₀ b D (Mirror.fee I r/2)*overlapCost d S ψ := by
  have hu : Skein.single d (Aegis.main I r S) (Stem.input r 𝔘 ψ) ≤
      2*overlapCost d S ψ := by
    rw [Skein.single,sum_comm,Fintype.sum_bool,two_mul]
    exact add_le_add (front_moment hr hp hP ht hd hl h₀ hc t e₀ Q S ψ true)
      (front_moment hr hp hP ht hd hl h₀ hc t e₀ Q S ψ false)
  have hq := rear_moments hr hp ht hd hl h₀ hc t P e₀ Q S ψ
  refine combine ha hh hb hD hu hq.1 hq.2 h₁ h₂ hk ?_
  rw [accounts,le_div_iff₀ (by positivity),mul_comm]
  exact Aegis.budget hr hp ht hd hl h₀ hc t P e₀ Q S hv

end Quill
end Moat
