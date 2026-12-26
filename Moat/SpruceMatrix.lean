module

public import Moat.BrambleMesh
public import Moat.BambooEmit

/-! # Regularity and support of the bare trimer coefficient
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Spruce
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


variable {T : Skein.Input L (Bool × J) (Wave (Mirror.Space (Fin 9) (Site L)))}
    {η ρ δ H p τ d X Y : ℝ}
local notation "𝑼" => Flux.source (Flux.collapse 𝕎 𝔽) T
local notation "𝑶" => (cut p z.w)
local notation "𝑹" => Lime.principal z.α z.e z.σ z.w
set_option maxHeartbeats 650000
local notation "𝑮" => Flux.outgoing 𝔪 𝑼
local notation "𝑴" => Flux.matrix z.σ 𝔪 (Flux.collapse 𝕎 𝔽)
set_option maxHeartbeats 1400000
theorem matrix (s : Mesh L z) (hz : Plateau.Window z.s z.p z.ε Z)
    (hf : Tray.Soft z.d 1 8 f) (hf' : Tariff.Supported (2*z.α) z.B z.w f)
    (hA : 0 ≤ A) (hF : Patchwork.Ends (2*z.α) (z.θ/4) A F 𝕊)
    (hM : Patchwork.Data (2*z.α) (z.θ/4) A C z.t 𝕄) :
    Skein.Regular z.d (34*(4^8*returnCost z A)) 8 (Skein.dispersive Skein.last 𝑴) ∧
    Skein.Off 𝒮 (PairLog.coefficient z.σ 𝑮) := by
  have hn : ∀ p, f p ≠ 0 → p ∉ 𝒮 :=
    fun _ hp => far_idle hf' s.concentration s.thin s.small_tip hp
  refine ⟨(returned s hz hf hf' hA hF hM).dispersive s.step s.wave (Skein.last_path L),?_⟩
  exact Skein.off_coeff (Flux.inactive (W:=𝕎) (Q:=𝔽) (m:=𝔪)
      (fun _ _ _ _ _ hv => hn _ (high_live hv)) (fun _ _ hm => excluded s hm) T) _

end Spruce
end Moat
