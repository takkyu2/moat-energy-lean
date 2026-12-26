module

public import Moat.BrambleTraces
public import Moat.BrambleRate
public import Moat.ClovePrice

/-! # A sharp estimate for both traces of the physical source
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bramble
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
set_option maxHeartbeats 1550000
local notation "𝒲₀" => (Skein.render (Skein.bulk
    (Skein.shiftV (PairLog.coefficient z.σ (Flux.outgoing 𝔪 𝑼)))))
theorem budget (s : Mesh L z) (hA : 0 ≤ A) (ha : A ≤ 2) (he : z.ε ≤ 1)
    (ht : Skein.raw 𝑻 ≤ 𝑉/n) : Loam.budget z A 1 𝑻 ≤ 64*𝑯₁ := by
  have hw := s.width
  have hv := volume_pos L
  have h₁ := s.positive
  have h₂ := s.eps
  rw [Clove.budget_eq]
  change Relay.energy r V ψ ≤ 𝑉/n at ht
  have h₀ : 0 ≤ Relay.energy r V ψ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans (b:=2*((1+(1:ℝ))*2)*((1+(1:ℝ))^3*z.w)*(𝑉/n)) ?_ ?_
  · gcongr
    exact s.unit
  exact le_of_eq (by ring)

theorem result (h : Mica.Tune L z η ρ δ H) (s : Mesh L z)
    (hz : Plateau.Window z.s z.p z.ε Z) (hf : Tariff.Supported (2*z.α) z.B z.w f)
    (hA : 0 ≤ A) (hF : Patchwork.Ends (2*z.α) (z.θ/4) A F 𝕊)
    (hM : Patchwork.Data (2*z.α) (z.θ/4) A C z.t 𝕄)
    (hp : 0 < p) (hp' : p ≤ 1) (hα : 8*z.α ≤ p^6) (hσ : z.σ ≤ p^6*z.w)
    (ha : A ≤ 2) (hz' : z.ε ≤ 1) (ht : 0 < τ) (ht₁ : Skein.raw 𝑻 ≤ 𝑉/n)
    (hx : Ribbon.Scale x L (p^6) (1/p) z.w) (hw : z.w ≤ 1/4) (hθ : z.θ/64 ≤ 1/8)
    (hn : 0 < n) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hm : |(∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)-n*𝑉| ≤ ε*(n*𝑉))
    (hs : Active (z.θ/64) z.w Y)
    (hc : ∀ v, Fiber.Far (1/(1/p^6)) (1/p^6) z.w v →
      Lagoon.bill r n 𝑴 V ψ (target z.w) Y v ≤ ε*(n*𝑉)) :
    Yarrow.tracesCost 𝒲₀ ≤ rate τ p ε x (z.B*z.w)*𝑯₁ := by
  have h₀ := exterior (T:=𝑻) h s hz hf hA hF hM hp hp'
    (by linarith only [s.grid.angle,hα]) hσ
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left (budget s hA ha hz' ht₁)
    (Loam.nonnegative hp hp'))
  have h₂ := (Flax.estimate hn s.width hp hp' s.fine he he' hm hc).2
  have h₃ := bound hx hw hθ hn he ht hs hm h₁ h₂
  have hw₁ := s.width.trans_le s.w_le
  rw [rate,mul_assoc]
  exact (traces (F:=F) (Z:=Z) (m:=m) (C:=C) (T:=𝑻) s hf ht).trans
    (mul_le_mul_of_nonneg_left h₃ (by unfold Cactus.factor;positivity))

end Bramble
end Moat
