module

public import Moat.SpruceMatrix
public import Moat.BrambleActual

/-! # The two axial frames in the dispersion norm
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
theorem frames (hs : Mesh L z) (hf : Frames z v R W Y Z) :
    Skein.Regular z.d 𝓓 8 (Skein.dispersive Skein.last 𝓕) ∧ Skein.Off 𝒮 𝓥 := by
  have hA : 0 ≤ 𝑨 := by linarith only [hs.eps]
  unfold Bramble.bare Wren.weights Wren.send Wren.receive
  exact matrix (T:=T) hs hf.receiver (Furrow.ready hs) (Furrow.remote_support hs hf.band)
    hA (Furrow.paired_ends hs hf) (Furrow.data hs hf)

end Spruce
end Moat
