module

public import Moat.PecanScore

/-! # Sharp endpoint contribution to the actual returning source
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Pecan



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

local notation "𝑫" => Flax.ceiling p (Balsa.bound p)

local notation "𝒓" => (z.e*log (1/z.w))

variable {φ : Momentum → ℝ} {u h₀ ν κ ξ t : ℝ}
    {T : Skein.Input L (Bool × Axial.Label L) (Wave (Space I (Site L)))}
    {Z₁ : Finset (Site L)}
local notation "𝛽" => (z.w/(32*D))
local notation "𝜎" => z.σ
local notation "𝑾" => (8*(D*z.w))
local notation "𝜹" => (2*((8:ℕ):ℝ)*z.u)
local notation "𝜂" => (D*(z.w⁻¹*(12*(2*𝜹))))
local notation "𝔇" => (Tansy.added 𝒳 Z₁ 8 z.w 𝛽 z.α φ T)
local notation "𝑰" => (Hyssop.ideal z.w n φ Y)
local notation "𝓜" => (∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)
local notation "𝓙" => (Loam.budget z A 1 𝑻)
local notation "𝓤" => (Flux.outgoing 𝔪 (𝑼+𝔇))
set_option exponentiation.threshold 5000

def front (D τ p η : ℝ) :=
  Mint.front D τ (π*Mica.leading η) (π*Loam.leak p)

def rest (D τ a w ν μ ε p : ℝ) :=
  Mint.side D τ (3*a) w (2*(Hyssop.main D+Hyssop.error D ν μ))
    (Hyssop.error D ν μ) (ε/p)

theorem change (h : Mica.Tune L z η ρ δ H) (s : Mesh L z)
    (hz : Plateau.Window z.s z.p z.ε Z) (hf : Tariff.Supported (2*z.α) z.B z.w f)
    (hA : 0 ≤ A) (hF : Patchwork.Ends (2*z.α) (z.θ/4) A F 𝕊)
    (hM : Patchwork.Data (2*z.α) (z.θ/4) A C z.t 𝕄)
    (ha : 0 ≤ a) (hp : 0 < p) (hp' : p ≤ 1) (hα : 8*z.α ≤ p^6) (hσ : z.σ ≤ p^6*z.w)
    (hτ : 0 < τ) (hn : 0 < n) (he : 0 ≤ ε) (he' : ε ≤ p^6) (hL : 4 ∣ L)
    (hm : |(∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)-n*𝑉| ≤ ε*(n*𝑉))
    (hs : Active (z.θ/64) (ε*z.w) Y)
    (hc : ∀ v, Fiber.Far (1/(1/p^6)) (1/p^6) z.w v →
      Lagoon.bill r n 𝑴 V ψ (target z.w) Y v ≤ ε*(n*𝑉))
    (hx : Ribbon.Scale x L (p^6) (1/p) z.w) (ht : z.θ/64 ≤ x^360)
    (hφ : LZ.Profile φ) (hD : Offset.Tame D φ) (hDx : 4*D ≤ 1/x)
    (hβ : 3*𝜎 < 𝛽) (hw : 𝑾 ≤ z.α/4)
    (hl : 4*D*Sage.slide D ε x ≤ 1)
    (hx' : 4*x^350 ≤ 1/8) (hu : 𝑾+𝜹 ≤ 1/4)
    (hr : 2*D*(2*𝛽+𝜹+ε*z.w+4*x^350*(4*(D*z.w))) ≤ z.w)
    (ha' : z.θ/64+𝑾+𝜹 ≤ z.α/2)
    (hν : 0 ≤ ν) (hi : Tansy.discrepancy n 𝒳 Z₁ 8 T Y ≤ ν*(n*𝑉)) :
    Lime.diagonal 𝜎 𝔇 + 4*Anise.signed 𝜎 𝔇 𝑼 +
      2*Lime.exchange 𝜎 𝔇 𝔇 + PairLog.contact (3*a) 𝔇 ≤
      gain φ D ε x p * 𝑯₁ +
      (front D τ p η * 𝓙 + rest D τ a z.w ν 𝜂 ε p * 𝑯₁) := by
  have he₁ := he'.trans (pow_le_one₀ hp.le hp')
  obtain ⟨h₁,h₂⟩ := Mint.budget h s hz hf hA hF hM hp hp' hα hσ hn he he₁ hm hc
  rw [←mul_assoc] at h₁
  rw [←mul_assoc π] at h₂
  have hv := volume_pos L
  have hh : 𝓜 ≤ 2*(n*𝑉) := by
    linarith only [le_of_abs_le hm,mul_le_of_le_one_left (by positivity : 0 ≤ n*𝑉) he₁]
  have h₃ := Hyssop.result s hD hL hx (by linarith only [hDx,hD.one]) he₁ ht hs
    hβ hw hx' hu hr ha' hn hν hτ (by positivity : 0 ≤ 3*a) hh hi h₁ h₂
  exact h₃.trans (add_le_add (model_le s hL hx ht hφ hD hDx hp hσ hn he he₁ hm hs hβ hw hl)
    le_rfl)

end Pecan
end Moat
