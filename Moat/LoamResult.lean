module

public import Moat.LoamCap
public import Moat.LoamTally
public import Moat.QuillJoint

/-! # A physical trimer price with exact principal coefficient and vanishing exterior
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Loam


open Moat.Quill Moat.Chords Moat.Shear Moat.Compass Moat.Vane Moat.Spectral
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

def budget (z : Size) (A B : ℝ) (T : Skein.Input L (Bool × J) E) :=
  Lime.pool ((1+z.e)*A) (cost L z B) T

def remainder (z : Size) (V : Site L → Site L → E) :=
  Lime.bill (fun P v => Lime.direct z.σ P v-Lime.principal z.α z.e z.σ z.w P v) V +
    2*Lime.exchange z.σ V V

theorem result (h : Mica.Tune L z η ρ δ H) (s : Mesh L z)
    (hz : Plateau.Window z.s z.p z.ε Z) (hf : Tariff.Supported (2*z.α) z.B z.w f)
    (hA : 0 ≤ A) (hF : Patchwork.Ends (2*z.α) (z.θ/4) A F 𝕊)
    (hM : Patchwork.Data (2*z.α) (z.θ/4) A C z.t 𝕄)
    (ha : 0 ≤ a) (hp : 0 < p) (hp' : p ≤ 1) (hα : z.α ≤ p^6) (hσ : z.σ ≤ p^6*z.w)
    (hτ : 0 < τ) (hd : 0 < d) (hD : cap p ≤ D)
    (hv : ∀ P v, V P v ≠ 0 → 𝑶 v ∧ Lime.left z.σ z.w P v ≤ D ∧
      |Lime.direct z.σ P v - 𝑹 P v| ≤ D)
    (hx : Lime.bill (Lime.mask 𝑶) V ≤ X) (hy : Lime.bill (Lime.mask 𝑶) (𝑼-V) ≤ Y) :
    PairLog.weighted a z.σ (Flux.outgoing 𝔪 𝑼) ≤
      log (1/z.w)*budget z A (Mica.leading η) T + PairLog.contact (3*a) 𝑼 +
      remainder z V +
      Lime.penalty τ d D (budget z A Mica.extra T) (budget z A (leak p) T) X Y := by
  have h₀ := Quill.lifted (f:=f) s hz hF hM
  obtain ⟨hw,hq⟩ := weaken s h₀.1 h₀.2
  have ht := tally (J:=J) h s hz hf hp hp' hα hσ
  have he : log (1/z.w)*budget z A (Mica.leading η) T =
      Lime.pool ((1+z.e)*A) (log (1/z.w)*cost L z (Mica.leading η)) T := by
    unfold budget Lime.pool;ring
  rw [he]
  refine Lime.flux s.narrow (s.inner.trans s.tiny) s.width s.tiny s.positive s.unit
    s.log_bound s.strict s.large s.fine (by linarith only [s.angle]) ha hA s.grid₀ hw hq s.slope
    (fun _ _ _ hv => far_side s hf hv) (mask_one (z:=z))
    (fun j => (ht j).1) (fun j => (ht j).2.1) (fun j => (ht j).2.2)
    hτ hd ((cap_pos hp hp').le.trans hD) hv ?_ hx hy
  intro P v hu hk
  obtain ⟨j,i,hi,hj⟩ := Flux.witness hu
  exact (inside hp hp' s.width s.narrow s.grid.angle (by linarith only [s.angle]) hk
    (hq.active s.grid₀ s.slope hi hj)).trans hD

end Loam
end Moat
