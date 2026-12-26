module

public import Moat.BrambleTail
public import Moat.AloeBudget

/-! # Contact trace for an emitted column with a cut model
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


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : Skein.Input L (Bool × J) E} {V : Site L → Site L → E}
    {η ρ δ H p τ d X Y : ℝ}
local notation "𝑼" => Flux.source (Flux.collapse 𝕎 𝔽) T
local notation "𝑶" => (cut p z.w)
local notation "𝑹" => Lime.principal z.α z.e z.σ z.w
set_option maxHeartbeats 650000
theorem exterior (h : Mica.Tune L z η ρ δ H) (s : Mesh L z)
    (hz : Plateau.Window z.s z.p z.ε Z) (hf : Tariff.Supported (2*z.α) z.B z.w f)
    (hA : 0 ≤ A) (hF : Patchwork.Ends (2*z.α) (z.θ/4) A F 𝕊)
    (hM : Patchwork.Data (2*z.α) (z.θ/4) A C z.t 𝕄)
    (hp : 0 < p) (hp' : p ≤ 1) (hα : z.α ≤ p^6) (hσ : z.σ ≤ p^6*z.w) :
    Lime.bill (Lime.tail 𝑶 (fun _ _ => 1)) 𝑼 ≤
      leak p * Loam.budget z A 1 T := by
  have h₀ := Quill.lifted (f:=f) s hz hF hM
  obtain ⟨hw,hq⟩ := weaken s h₀.1 h₀.2
  have ht := Loam.tally (J:=J) h s hz hf hp hp' hα hσ
  rw [←Lupin.linear]
  exact outer s.width s.narrow (by linarith only [s.angle]) s.positive hA s.grid₀ hw hq
    (fun j => (ht j).2.2)

end Bramble
end Moat
