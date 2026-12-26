module

public import Moat.BrambleResult
public import Moat.FloretFrames

/-! # Contact norm for the two axial frames
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bramble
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
local notation "𝑴" => Wren.weights W Y Z z
local notation "𝑻" => Flux.incoming r V ψ
local notation "𝑼" => Flux.source 𝑴 𝑻
local notation "𝔪" => (fun k p : Site L => -(Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) k *
    Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) p))
local notation "𝒲₀" => (Skein.render (Skein.bulk
    (Skein.shiftV (PairLog.coefficient z.σ (Flux.outgoing 𝔪 𝑼)))))
set_option maxHeartbeats 2400000
theorem frames (s : Mesh L z) (hf : Frames z v R W Y Z) (htune : Mica.Tune L z η ρ Δ H₀)
    (hp : 0 < p) (hp' : p ≤ 1) (hα : 8*z.α ≤ p^6) (hσ : z.σ ≤ p^6*z.w)
    (hz : z.ε ≤ 1) (hτ : 0 < τ) (hn : 0 < g₀) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (ht : Skein.raw 𝑻 ≤ 𝑉/g₀) (hx : Ribbon.Scale x L (p^6) (1/p) z.w)
    (hm : |(∑ o, ∑ ζ, ‖fourier (G₁ o) ζ‖^2)-g₀*𝑉| ≤ ε*(g₀*𝑉))
    (hs : Flax.Active (z.θ/64) (ε*z.w) G₁)
    (hc : ∀ v, Fiber.Far (1/(1/p^6)) (1/p^6) z.w v →
      Lagoon.bill r g₀ (Wren.weights W Y Z z) V ψ (Wren.target z.w) G₁ v ≤ ε*(g₀*𝑉)) :
    Yarrow.tracesCost 𝒲₀ ≤ rate τ p ε x (z.B*z.w) * (z.w/g₀*𝑉) := by
  have hd₀ := remote_support s hf.band
  have hA : 0 ≤ 𝑨 := by linarith only [s.eps]
  have ha : 𝑨 ≤ 2 := by linarith only [hz]
  have hw : z.w ≤ 1/4 := hx.high.trans (by
    linarith only [hx.drop (i:=0) (j:=800) (C:=4),show x^0 = 1 by norm_num])
  have hθ : z.θ/64 ≤ 1/8 := by linarith only [(Flax.limits s).1,s.margin]
  refine result (V:=V) (ψ:=ψ) (r:=r) htune s hf.receiver hd₀ hA
    (paired_ends s hf) (data s hf) hp hp' hα hσ ha hz hτ ht hx hw hθ hn he he' hm ?_ hc
  intro o k hk
  exact ⟨(hs o k hk).1.trans (mul_le_of_le_one_left s.width.le he'),(hs o k hk).2⟩

end Bramble
end Moat
