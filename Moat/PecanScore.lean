module

public import Moat.HyssopActual
public import Moat.SageResult
public import Moat.ClovePrice

/-! # The signed transfer coefficient in the finite box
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

def gain (φ : Momentum → ℝ) (D ε x p : ℝ) :=
  Lupin.signed (Sage.gain φ + Sage.defect D ε x p φ) ε

omit [Fintype I] in
theorem model_le (s : Mesh L z) (hL : 4 ∣ L)
    (hx : Ribbon.Scale x L (p^6) (1/p) z.w) (ht : z.θ/64 ≤ x^360)
    (hφ : LZ.Profile φ) (hD : Offset.Tame D φ) (hDx : 4*D ≤ 1/x)
    (hp : 0 < p) (hσ : 𝜎 ≤ p^6*z.w) (hn : 0 < n) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hm : |𝓜-n*𝑉| ≤ ε*(n*𝑉)) (hs : Active (z.θ/64) (ε*z.w) Y)
    (hβ : 3*𝜎 < 𝛽) (hw : 𝑾 ≤ z.α/4)
    (hl : 4*D*Sage.slide D ε x ≤ 1) :
    Lime.diagonal 𝜎 𝑰 + 4*Anise.signed 𝜎 𝑰 𝑹 ≤ gain φ D ε x p * 𝑯₁ := by
  have hw₀ := s.width
  have h₁ := le_mul_of_one_le_left hw₀.le hD.one
  have hw₁ : z.w ≤ 1/4 := by linarith only [h₁,hw,s.angle]
  have ht₁ : z.θ/64 ≤ 1/8 := by linarith only [s.margin,s.grid.narrow,s.angle]
  have h₂ : 1 ≤ p^6*z.w*L := s.large.trans (mul_le_mul_of_nonneg_right hσ (by positivity))
  have h₃ := (lt_div_iff₀ (by linarith only [hD.one] : 0 < 32*D)).mp hβ
  have h₄ : 4*D*𝜎 ≤ z.w := by linarith only [h₃,mul_pos (zero_lt_one.trans_le hD.one) s.narrow]
  rw [Sage.score (Lupin.expand hw₀ he₁ hs) hw₁ ht₁ hn hw₀,gain]
  refine le_trans (mul_le_mul_of_nonneg_left (Tulip.score_le ?_) (by positivity))
    (Lupin.weighted_mass hw₀ hn hm)
  intro o ζ hζ
  have hh := hs o ζ hζ
  have hi := Sage.result hL hx hφ hD hDx hp h₂ he he₁ hl hh.1 (hh.2.trans ht) s.narrow.le h₄
  linarith only [le_of_abs_le hi]

end Pecan
end Moat
