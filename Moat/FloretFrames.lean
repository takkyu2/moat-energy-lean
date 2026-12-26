module

public import Moat.MallowChoose
public import Moat.ElmFrames

/-! # Pricing the corrected trimer on the measured return frames
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Floret
open Moat.Mirror Moat.Quill Moat.Spectral Moat.Shear Moat.Chords Moat.Furrow
variable {L : ℕ} [NeZero L] {Z Y W : Finset (Site L)}
    {ε d v R τ p x η ρ Δ H₀ a g₀ r C₁ ξ : ℝ} {z : Size}
    {I : Type} [Fintype I] {ψ : Wave (Site L)}
    {V : Site L → Bool × Axial.Label L → Op I (Site L)}
    {φ : Momentum → ℝ}
    {T₁ : Skein.Input L (Bool × Axial.Label L) (Wave (Space I (Site L)))}
    {G₁ : Bool → Site L → Wave (Space I (Site L))}
    {G : Site L → Site L → Site L → Wave (Space I (Site L))}
    {β : Transfer.Point → ℝ} {R₁ δ₀ τ₀ a₀ y J : ℝ}
local notation "𝑉" => volume L
local notation "𝒳" => Cloud.part L z.u
local notation "𝑨" => (1+z.ε)
local notation "𝓘" => (∑ i, Cumin.ideal z.w β i (G₁ i))
local notation "𝖆" => (4*Cumin.loss C₁ R₁ δ₀ τ₀)
local notation "𝖕" => (16*R₁*z.w)
local notation "𝖓" => ((4*g₀:ℝ):ℂ)
local notation "𝒃" => (Lotus.score L C₁ z.w β)
local notation "𝖙" => Lotus.tariff C₁ R₁ p a₀ δ₀ τ₀ y 𝒃
local notation "𝜂" => (C₁*(z.w⁻¹*(12*(2*(2*((8:ℕ):ℝ)*z.u)))))
local notation "𝕯" => Mallow.fee φ β C₁ R₁ τ p d ε x (z.e*log (1/z.w)) a z.w ε 𝜂 δ₀ τ₀ a₀ y r
set_option maxHeartbeats 4000000

def main (C₁ : ℝ) (φ : Momentum → ℝ)
    (T₁ : Skein.Input L (Bool × Axial.Label L) (Wave (Space I (Site L)))) (r : ℝ) (z : Size) (W Y Z : Finset (Site L))
    (V : Site L → Bool × Axial.Label L → Op I (Site L)) (ψ : Wave (Site L)) :=
  Flux.outgoing (fun k p => -(Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) k *
    Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) p))
    (Flux.source (Wren.weights W Y Z z) (Flux.incoming r V ψ) +
      Tansy.added (Cloud.part L z.u) W 8 z.w (z.w/(32*C₁)) z.α φ T₁)

theorem frames (s : Mesh L z) (hf : Frames z v R W Y Z)
    (htune : Mica.Tune L z η ρ Δ H₀) (ha : 0 ≤ a) (hp : 0 < p) (hp' : p ≤ 1) (hα : 8*z.α ≤ p^6) (hσ : z.σ ≤ p^6*z.w)
    (hB : z.B*z.w ≤ z.totalWidth) (hb : 1/p ≤ z.B)
    (hτ : 0 < τ) (hd : 0 < d) (hn : 0 < g₀) (he : 0 ≤ ε) (he' : ε ≤ p^6) (hL : 4 ∣ L)
    (hm : |(∑ o, ∑ ζ, ‖fourier (G₁ o) ζ‖^2)-g₀*𝑉| ≤ ε*(g₀*𝑉))
    (hs : Flax.Active (z.θ/64) (ε*z.w) G₁)
    (hc : ∀ v, Fiber.Far (1/(1/p^6)) (1/p^6) z.w v →
      Lagoon.bill r g₀ (Wren.weights W Y Z z) V ψ (Wren.target z.w) G₁ v ≤ ε*(g₀*𝑉))
    (hx : Ribbon.Scale x L (p^6) (1/p) z.w) (ht : z.θ/64 ≤ x^360)
    (hφ : LZ.Profile φ) (hD : Offset.Tame C₁ φ) (hDx : 4*C₁ ≤ 1/x)
    (hβ : 3*z.σ < (z.w/(32*C₁))) (hw : (8*(C₁*z.w)) ≤ z.α/4)
    (hl : 4*C₁*Sage.slide C₁ ε x ≤ 1)
    (hx' : 4*x^350 ≤ 1/8) (hu : (8*(C₁*z.w))+(2*((8:ℕ):ℝ)*z.u) ≤ 1/4)
    (hr : 2*C₁*(2*(z.w/(32*C₁))+(2*((8:ℕ):ℝ)*z.u)+ε*z.w+4*x^350*(4*(C₁*z.w))) ≤ z.w)
    (ha' : z.θ/64+(8*(C₁*z.w))+(2*((8:ℕ):ℝ)*z.u) ≤ z.α/2)
    (hi : Tansy.discrepancy g₀ 𝒳 W 8 T₁ G₁ ≤ ε*(g₀*𝑉))
    (hb₀ : Dill.Tame C₁ β) (hR : 64*C₁ ≤ R₁) (hc₀ : 4*C₁ ≤ 1/p)
    (hp₀ : p^6 ≤ 1/(2*C₁)) (hσ₀ : 3*z.σ < p^6*z.w) (he₀ : ε ≤ 1/(16*C₁))
    (hr₀ : 2*C₁*(z.w/(8*C₁)+z.w/(16*C₁)+4*x^350*(4*(C₁*z.w))) ≤ z.w)
    (hg : ∀ k u v, G k u v ≠ 0 → z.σ^2 ≤ PairLog.sumSq k u v ∧ Cotton.strip 𝖕 k u)
    (hj : Cotton.separate G)
    (hg' : Fennel.bill z.σ (𝖓 • G-𝓘) ≤ 𝖆*(z.w*𝑉^2*(g₀*𝑉)))
    (ha₀ : Transfer.Admissible β) (hr₁ : 0 ≤ r) (hJ : J ≤ 𝖙 * (z.w/g₀*𝑉))
    (h₀ : Mallow.rate C₁ R₁ a τ p η ≤ ξ) (hs₁ : 𝕯 ≤ Mallow.limit φ β + ξ) :
    PairLog.weighted a z.σ (G+main C₁ φ T₁ r z W Y Z V ψ) + r*J ≤
      Clove.price z a η ξ 𝑨 * Relay.energy r V ψ + (Mallow.limit φ β + ξ)*(z.w/g₀*𝑉) := by
  have hd₀ := remote_support s hf.band
  have hA : 0 ≤ 𝑨 := by linarith only [s.eps]
  exact Mallow.result (V:=V) (ψ:=ψ) (r:=r) htune s hf.receiver hd₀ hA
    (paired_ends s hf) (data s hf) ha hp hp' hα hσ hB hb hτ hd hn he he' hL
    hm hs hc hx ht hφ hD hDx hβ hw hl hx' hu hr ha' he hi hb₀ hR hc₀ hp₀ hσ₀ he₀ hr₀
    hg hj hg' ha₀ hr₁ hJ h₀ hs₁

end Floret
end Moat
