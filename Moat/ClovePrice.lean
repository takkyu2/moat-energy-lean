module

public import Moat.CloveBudget

/-! # Two-term upper bound for the bare physical pair of creators
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Clove


open Moat.Quill Moat.Chords Moat.Shear Moat.Compass Moat.Vane Moat.Spectral
variable {L : ℕ} [NeZero L] {I : Type} [Fintype I]
    {Z : Finset (Site L)} {a b c h r D : ℝ} {k q v : Site L}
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

variable {F : Bool → (Axial.Label L) → Site L → ℝ} {m : Site L → ℝ} {A C : ℝ}
local notation "𝕊" => Sill.send (2*z.α) Z (Aperture.disk L z.p) m
local notation "𝕄" => Patchwork.couple F (Sill.send (2*z.α) Z (Aperture.disk L z.p) m)
local notation "𝕎" => Tray.run (Cloud.part L z.u)
    (Receiver.fold (Patchwork.lift (2*z.α) C (Patchwork.couple F (Sill.send (2*z.α) Z (Aperture.disk L z.p) m)))) 8
local notation "𝔽" => Receiver.byAxis (Axial.Label L) (Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8) f)
local notation "𝔪" => (fun k p : Site L => -(Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) k *
    Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) p))



open Moat.Flax Moat.Mirror Moat.Loam Moat.Wren
variable {Y : Bool → Site L → Wave (Space I (Site L))}
    {V : Site L → Bool × Axial.Label L → Op I (Site L)} {ψ : Wave (Site L)}
    {η ρ δ H p τ d ε n x : ℝ}
local notation "𝑴" => Flux.collapse 𝕎 𝔽
local notation "𝑻" => Flux.incoming r V ψ
local notation "𝑼" => Flux.source 𝑴 𝑻
local notation "𝑶" => (Loam.cut p z.w)
local notation "𝑹" => model p z.w n Y
local notation "𝑯₁" => (z.w/n*𝑉)
set_option maxHeartbeats 700000

local notation "𝑫" => Flax.ceiling p (Balsa.bound p)

variable {κ : ℝ}
local notation "𝒓" => (z.e*log (1/z.w))
local notation "𝑬" => (Relay.energy r V ψ)

def price (z : Size) (a η κ A : ℝ) :=
  2*(((1+z.e)*A)*((1+z.ε)^3*(((log (1/z.w)+3*π*a)*Mica.leading η + κ)*z.w)))

theorem budget_eq (z : Size) (A r : ℝ)
    (V : Site L → Bool × Axial.Label L → Op I (Site L)) (ψ : Wave (Site L)) :
    Loam.budget z A 1 (Flux.incoming r V ψ) =
      2*((1+z.e)*A)*((1+z.ε)^3*z.w)*Relay.energy r V ψ := by
  have hv := volume_pos L
  unfold budget Loam.cost Lime.pool Flux.incoming Relay.energy
  field_simp

theorem result (h : Mica.Tune L z η ρ δ H) (s : Mesh L z)
    (hz : Plateau.Window z.s z.p z.ε Z) (hf : Tariff.Supported (2*z.α) z.B z.w f)
    (hA : 0 ≤ A) (hF : Patchwork.Ends (2*z.α) (z.θ/4) A F 𝕊)
    (hM : Patchwork.Data (2*z.α) (z.θ/4) A C z.t 𝕄)
    (ha : 0 ≤ a) (hp : 0 < p) (hp' : p ≤ 1) (hα : 8*z.α ≤ p^6) (hσ : z.σ ≤ p^6*z.w)
    (hB : z.B*z.w ≤ z.totalWidth) (hb : 1/p ≤ z.B)
    (hτ : 0 < τ) (hd : 0 < d) (hn : 0 < n) (he : 0 ≤ ε) (he' : ε ≤ p^6) (hL : 4 ∣ L)
    (hm : |(∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)-n*𝑉| ≤ ε*(n*𝑉))
    (hs : Active (z.θ/64) (ε*z.w) Y)
    (hc : ∀ v, Fiber.Far (1/(1/p^6)) (1/p^6) z.w v →
      Lagoon.bill r n 𝑴 V ψ (target z.w) Y v ≤ ε*(n*𝑉))
    (hx : Ribbon.Scale x L (p^6) (1/p) z.w) (ht : z.θ/64 ≤ x^360)
    (hr : Lupin.rate τ p ≤ κ)
    (hs₁ : Lupin.side τ p d ε x 𝒓 ≤ Lupin.limit + κ) :
    PairLog.weighted a z.σ (Flux.outgoing 𝔪 𝑼) ≤
      price z a η κ A * 𝑬 + (Lupin.limit + κ)*𝑯₁ := by
  have h₁ := Lupin.result h s hz hf hA hF hM ha hp hp' hα hσ hB hb hτ hd hn he he' hL
    hm hs hc hx ht
  have h₂ := truncated (T:=𝑻) h s hz hf hA hF hM ha hp hp'
    (by linarith only [hα,s.grid.angle]) hσ
  have h₃ : 0 ≤ Loam.budget z A 1 𝑻 := by
    have he := s.positive
    have he' := s.eps
    have hw := s.width
    rw [budget_eq,Relay.energy]
    positivity
  have hw := s.width
  have hv := volume_pos L
  refine h₁.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right hs₁ (by positivity)))
  refine (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl hr) h₃) h₂).trans_eq ?_
  rw [budget_eq,price]
  ring

end Clove
end Moat
