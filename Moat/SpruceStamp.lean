module

public import Moat.SpruceFrames

/-! # Applying the cut to a realized matrix before substituting scales
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Spruce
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

variable {T : Skein.Input L (Bool × Axial.Label L) (Wave (Mirror.Space (Fin 9) (Site L)))}
local notation "𝔪" => (fun k p : Site L => -(Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) k *
    Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) p))
local notation "𝒮" => Spectral.edges L (16*z.δ^2) z.h₀
local notation "𝓕" => Flux.matrix z.σ 𝔪 𝑴
local notation "𝓓" => (34*(4^8*Quill.returnCost z 𝑨))
local notation "𝓥" => PairLog.coefficient z.σ (Bramble.bare z W Y Z T)
set_option maxHeartbeats 1600000
variable {t b R₀ Q U P M : ℝ} {K : Finset (Site L)}
local notation "𝑯" => Aegis.main (Fin 9) r 𝒮
local notation "𝑭" => Aegis.main (Fin 9) r (∅ : Finset (Site L))
local notation "𝓩" => Skein.render (Skein.bulk (Skein.shiftV 𝓥))
local notation "𝓤" => Nettle.response 𝒮 (Skein.combined 𝑯 0 𝓥)
theorem stamp (hs : Mesh L z) (hf : Frames z v R W Y Z)
    (hZ : Pane.Frame b Z) (hd : 128/(b*L) ≤ z.d) (hL : 1 ≤ b*L)
    (hh : 𝒮 ⊆ shell L b) (hL' : 1 ≤ z.d*L)
    (hr : 1 < r) (hr' : r ≤ 2) (ht : 1 ≤ t)
    (hp : ∀ y, ∑ i, ‖T y i‖^2 ≤ P) (hp₀ : 0 ≤ P)
    (hR : Skein.raw T ≤ R₀) (hq : Skein.single z.d 𝑯 T+Skein.pair z.d 𝑯 T ≤ Q)
    (hu : Skein.single z.d 𝑭 T ≤ U) (hk : (K.card:ℝ) ≤ M) :
    ∃ V : Site L → Wave (Space (Fin 9) (Site L)), (∀ x ∈ K, V x = 0) ∧
      ∑ x, ‖lower (𝑭 x) (V x)‖^2 ≤ r^3*Yarrow.tracesCost 𝓩 + Bamboo.margin t 𝓓 R₀ ∧
      ∑ x, ‖𝓤 x-V x‖^2 ≤ Bamboo.loss L z.d t b 𝓓 R₀ Q U P M := by
  obtain ⟨hA,ho⟩ := frames (T:=T) hs hf
  have hv : Skein.build (Skein.dispersive Skein.last 𝓕) T =
      Skein.bulk (Skein.shiftV 𝓥) := Skein.last_build (Flux.built z.σ 𝔪 𝑴 T)
  rw [Bamboo.emitted ho]
  exact Bamboo.result hZ hs.step hd hL hh hL' hr hr' ht hA hv (Bamboo.live ho)
    hp hp₀ hR hq hu hk

end Spruce
end Moat
