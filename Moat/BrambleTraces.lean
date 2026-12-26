module

public import Moat.BrambleMesh

/-! # Third leg support of the physical contact response
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bramble
open Moat.Loam Moat.Quill Moat.Chords Moat.Shear Moat.Compass Moat.Vane Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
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

variable {F : Bool → J → Site L → ℝ} {m : Site L → ℝ} {A C : ℝ}
local notation "𝕊" => Sill.send (2*z.α) Z (Aperture.disk L z.p) m
local notation "𝕄" => Patchwork.couple F (Sill.send (2*z.α) Z (Aperture.disk L z.p) m)
local notation "𝕎" => Tray.run (Cloud.part L z.u)
    (Receiver.fold (Patchwork.lift (2*z.α) C (Patchwork.couple F (Sill.send (2*z.α) Z (Aperture.disk L z.p) m)))) 8
local notation "𝔽" => Receiver.byAxis J (Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8) f)
local notation "𝔪" => (fun k p : Site L => -(Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) k *
    Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) p))


variable {X₀ : Type}
    {T : Skein.Input L (Bool × J) (Wave X₀)}
    {η ρ δ H p τ d X Y : ℝ}
local notation "𝑼" => Flux.source (Flux.collapse 𝕎 𝔽) T
local notation "𝑶" => (cut p z.w)
local notation "𝑹" => Lime.principal z.α z.e z.σ z.w
set_option maxHeartbeats 1200000
theorem traces (s : Mesh L z) (hf : Tariff.Supported (2*z.α) z.B z.w f)
    (ht : 0 < τ) :
    Yarrow.tracesCost (Skein.render (Skein.bulk
      (Skein.shiftV (PairLog.coefficient z.σ (Flux.outgoing 𝔪 𝑼))))) ≤
      Cactus.factor τ (z.B*z.w) / 2 * Lime.bill (fun _ _ => 1) 𝑼 := by
  have hh := s.width.trans_le s.w_le
  refine Cactus.result s.narrow ht (fun k l => by rw [mul_comm]) (mask_one (z:=z))
    hh (s.fine.trans (mul_le_mul_of_nonneg_right s.w_le (by positivity))) ?_
  intro P v hu
  obtain ⟨_,_,_,hj⟩ := Flux.witness hu
  exact (hf.2 v (high_live hj)).2

end Bramble
end Moat
