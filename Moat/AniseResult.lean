module

public import Moat.AniseShift

/-! # Signed endpoint inequality for the actual transverse source
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Anise
open Moat.Shear Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k l v q P ζ : Site L}
    {r w a σ t τ e δ α β R C D : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V W : Site L → Site L → E} {F G : Site L → Site L → Site L → E}
    {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)
local notation "𝕆" => Flux.outgoing m

open Moat.Quill
variable {z : Size}
local notation "𝜎" => z.σ
local notation "𝜃" => z.θ
local notation "𝛏" => Vane.escape (Cloud.part L z.u) 8 𝜃 (2*𝜎)
local notation "𝔪" => (fun k p : Site L => -(𝛏 k*𝛏 p))
local notation "𝒳" => (Cloud.part L z.u)
local notation "𝑩" => z.w/(32*C)
local notation "𝑼" => z.α
local notation "𝒲" => (8*(C*z.w))
local notation "𝜹" => (2*((8:ℕ):ℝ)*z.u)

variable {Z : Finset (Site L)} {φ : Momentum → ℝ}
    {T : Skein.Input L (Bool × Axial.Label L) E}
local notation "𝔇" => (Tansy.added 𝒳 Z 8 z.w 𝑩 𝑼 φ T)
variable {J : Type} [Fintype J] {Y : Finset (Site L)}
    {f g₀ : Site L → ℝ} {A B : ℝ} {F₀ : Bool → J → Site L → ℝ}
    {S : Skein.Input L (Bool × J) E}
local notation "𝕊" => Sill.send (2*z.α) Y (Aperture.disk L z.p) g₀
local notation "𝕄" => Patchwork.couple F₀ (Sill.send (2*z.α) Y (Aperture.disk L z.p) g₀)
local notation "𝕎" => Tray.run (Cloud.part L z.u)
    (Receiver.fold (Patchwork.lift (2*z.α) B (Patchwork.couple F₀ (Sill.send (2*z.α) Y (Aperture.disk L z.p) g₀)))) 8
local notation "𝔽" => Receiver.byAxis J (Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8) f)
local notation "𝔘" => (Flux.source (Flux.collapse 𝕎 𝔽) S)

set_option maxHeartbeats 600000
theorem result (s : Mesh L z) (hd : Offset.Tame C φ) (ha : 0 ≤ a)
    (hw : 𝒲 ≤ 𝑼/4) (hb : 3*𝜎 < 𝑩)
    (hz : Plateau.Window z.s z.p z.ε Y) (hf : Tariff.Supported (2*z.α) z.B z.w f)
    (hF : Patchwork.Ends (2*z.α) (z.θ/4) A F₀ 𝕊)
    (hM : Patchwork.Data (2*z.α) (z.θ/4) A B z.t 𝕄) :
    PairLog.weighted a 𝜎 (Flux.outgoing 𝔪 (𝔘+𝔇)) ≤
      PairLog.weighted 0 𝜎 (Flux.outgoing 𝔪 𝔘) + contact (3*a) 𝔘 +
      Lime.diagonal 𝜎 𝔇 + 4*signed 𝜎 𝔇 𝔘 +
      2*Lime.exchange 𝜎 𝔇 𝔇 + contact (3*a) 𝔇 := by
  refine weighted s hd ha hw hb ?_ ?_
  · intro P v hv
    obtain ⟨j,p,-,hq⟩ := Flux.witness hv
    exact (hf.2 _ (Quill.high_live hq)).1
  intro k l v hv
  have h₁ : 𝔪 k l ≠ 0 := fun he => hv (by unfold Flux.outgoing; rw [he]; simp)
  have h₂ : 𝔘 (k+l) v ≠ 0 := fun he => hv (by simp [Flux.outgoing,he])
  obtain ⟨j,p,hp,-⟩ := Flux.witness h₂
  exact Quill.cutoff s (Quill.lifted s hz hF hM (f:=f)).1 h₁ hp v

end Anise
end Moat
