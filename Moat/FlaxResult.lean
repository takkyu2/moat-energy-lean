module

public import Moat.FlaxEstimate
public import Moat.FlaxPrice

/-! # Physical trimer substitution reduced to scalar rows on one compact region
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Flax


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



open Moat.Mirror Moat.Loam Moat.Wren
variable {Y : Bool → Site L → Wave (Space I (Site L))}
    {V : Site L → Bool × Axial.Label L → Op I (Site L)} {ψ : Wave (Site L)}
    {η ρ δ H p τ d ε n : ℝ}
local notation "𝑴" => Flux.collapse 𝕎 𝔽
local notation "𝑻" => Flux.incoming r V ψ
local notation "𝑼" => Flux.source 𝑴 𝑻
local notation "𝑶" => (Loam.cut p z.w)
local notation "𝑹" => model p z.w n Y
local notation "𝑯₁" => (z.w/n*𝑉)
set_option maxHeartbeats 700000

def ceiling (p D : ℝ) := max (Loam.cap p) (D+1/(π*p^6))

theorem result (h : Mica.Tune L z η ρ δ H) (s : Mesh L z)
    (hz : Plateau.Window z.s z.p z.ε Z) (hf : Tariff.Supported (2*z.α) z.B z.w f)
    (hA : 0 ≤ A) (hF : Patchwork.Ends (2*z.α) (z.θ/4) A F 𝕊)
    (hM : Patchwork.Data (2*z.α) (z.θ/4) A C z.t 𝕄)
    (ha : 0 ≤ a) (hp : 0 < p) (hp' : p ≤ 1) (hα : 8*z.α ≤ p^6) (hσ : z.σ ≤ p^6*z.w)
    (hB : z.B*z.w ≤ z.totalWidth) (hb : 1/p ≤ z.B)
    (hτ : 0 < τ) (hd : 0 < d) (hn : 0 < n) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hm : |(∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)-n*𝑉| ≤ ε*(n*𝑉))
    (hs : Active (z.θ/64) z.w Y)
    (hc : ∀ v, Fiber.Far (1/(1/p^6)) (1/p^6) z.w v →
      Lagoon.bill r n 𝑴 V ψ (target z.w) Y v ≤ ε*(n*𝑉))
    (hD : ∀ o ζ v, fourier (Y o) ζ ≠ 0 → 𝑶 v →
      |Tiles.bare (ζ-v) (Tariff.band v)-Lime.rate z.w (jac o v)| ≤ D) :
    PairLog.weighted a z.σ (Flux.outgoing 𝔪 𝑼) ≤
      log (1/z.w)*Loam.budget z A (Mica.leading η) 𝑻 + PairLog.contact (3*a) 𝑼 +
      Loam.remainder z 𝑹 +
      Lime.penalty τ d (ceiling p D) (Loam.budget z A Mica.extra 𝑻) (Loam.budget z A (leak p) 𝑻)
        (4/p*𝑯₁) (ε/p*𝑯₁) := by
  obtain ⟨hx,hy⟩ := estimate hn s.width hp hp' s.fine he he' hm hc
  refine Loam.result h s hz hf hA hF hM ha hp hp' (by linarith only [hα,s.grid.angle]) hσ
    hτ hd (le_max_left ..) ?_ hx hy
  intro P v hv
  obtain ⟨hk,o,ho⟩ := live hv
  obtain ⟨hh,hj⟩ := hs o (P+v) ho
  refine ⟨hk,(exchange s hB hα hb hk hh hj hp hp').trans (le_max_left ..),?_⟩
  rw [Lime.direct_bare (pow_le_pow_left₀ s.narrow.le (hσ.trans hk.2) 2)]
  have h₁ := hD o (P+v) v ho hk
  rw [add_sub_cancel_right] at h₁
  have h₂ := local_rate s hB hα hb hk hh hj
  rw [abs_sub_comm] at h₂
  refine (abs_sub_le _ (Lime.rate z.w (jac o v)) _).trans
    ((add_le_add h₁ (h₂.trans ?_)).trans (le_max_right ..))
  exact div_le_div₀ zero_le_one s.log_bound (by positivity) (mul_le_mul_of_nonneg_left
    (hk.1.1 o) pi_pos.le)

end Flax
end Moat
