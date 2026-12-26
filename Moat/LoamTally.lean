module

public import Moat.LoamToll
public import Moat.MicaTune

/-! # Explicit sharp mass and uniform error prices for the received spectator
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Loam

open Moat.Chords Moat.Shear Moat.Spectral Moat.Quill
variable {L : ℕ} [NeZero L] {z : Size} {η ρ δ H a : ℝ}
    {f : Site L → ℝ}
local notation "𝑉" => volume L
local notation "𝒳" => Cloud.part L z.u
local notation "𝜇" => Tray.distribution (Cloud.part L z.u) 8
local notation "𝑯" => Tariff.low (2*z.α) z.B z.w


variable {J : Type} [Fintype J] {Z : Finset (Site L)} {p : ℝ}
local notation "𝔽" => Receiver.byAxis J (Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8) f)
local notation "𝔏" => Tariff.loss (2*z.α) z.B z.w 𝜇 f
local notation "𝑪" => Lime.charge z.α z.σ z.w
local notation "𝑶" => (cut p z.w)

def cost (L : ℕ) (z : Size) (c : ℝ) := (1+z.ε)^3*(c*z.w*volume L)

theorem radial (h : Mica.Tune L z η ρ δ H) (s : Mesh L z)
    (hf : Tariff.Supported (2*z.α) z.B z.w f)
    (hp : 0 < p) (hp' : p ≤ 1) (ha : z.α ≤ p^6) (hσ : z.σ ≤ p^6*z.w) (o : Bool) :
    (∑ k, 𝔏 o k ≤ Mica.leading η*z.w*𝑉) ∧
    (∑ k, 𝑪 k * 𝔏 o k ≤ Mica.extra*z.w*𝑉) ∧
    (∑ k, Lime.outside 𝑶 𝑪 k * 𝔏 o k ≤ leak p*z.w*𝑉) := by
  have hα := s.grid.angle
  have hh (q : Site L) (hq : 𝜇 q ≠ 0) : gap q 0 ≤ δ*z.w :=
    (Tray.width s.small hq).trans h.range
  have hi := Tariff.high_fit (by positivity : 0 < 2*z.α) s.width s.tiny h.shift hf
    (Tray.nonnegative 𝒳 8) (Tray.probability s.ready 8) hh o
  rw [show 2*z.α/2 = z.α by ring] at hi
  have ht : z.σ ≤ (z.B+1)*z.w := by linarith only [s.inner,s.w_le,s.width]
  have hb : (z.B+1)*z.w ≤ z.α^2 := by
    linarith only [h.mesh.small,Atlas.step_pos L,mul_pos h.mesh.range h.mesh.width]
  refine ⟨Fiber.oriented h.mesh (h.stable _) h.positive hi,?_,
    partial_sum s.width hα ha s.narrow h.floor ht s.large hb h.positive.le h.tail
      h.tol_pos.le (h.stable _) hi hp hp' hσ⟩
  have he := Mica.summed s.width hα (ha.trans (pow_le_one₀ hp.le hp')) s.narrow
    h.floor ht s.large hb h.positive.le h.tail h.tol_pos.le (h.stable _) hi
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ π*10^70)).trans_eq (by unfold Mica.extra;ring))
  simp only [Lime.charge,Mica.error,mul_sum,mul_assoc,le_refl]

omit [Fintype J] in
theorem tally (h : Mica.Tune L z η ρ δ H) (s : Mesh L z)
    (hz : Plateau.Window z.s z.p z.ε Z) (hf : Tariff.Supported (2*z.α) z.B z.w f)
    (hp : 0 < p) (hp' : p ≤ 1) (ha : z.α ≤ p^6) (hσ : z.σ ≤ p^6*z.w) (j : Bool × J) :
    Flux.tally (fun _ => 1) 𝔽 j ≤ cost L z (Mica.leading η) ∧
    Flux.tally 𝑪 𝔽 j ≤ cost L z Mica.extra ∧
    Flux.tally (Lime.outside 𝑶 𝑪) 𝔽 j ≤ cost L z (leak p) := by
  have hα := s.grid.angle
  have he := s.eps
  have hh := Lime.charge_nonneg (L:=L) s.width s.narrow hα (ha.trans (pow_le_one₀ hp.le hp'))
  have hw := Vane.weigh hz (by positivity : 0 < 2*z.α) s.eps s.back s.ready s.small s.drift
    z.B z.w 𝜇 f
  obtain ⟨h₁,h₂,h₃⟩ := radial h s hf hp hp' ha hσ j.1
  refine ⟨(hw (fun _ => 1) (fun _ => zero_le_one) j.1).trans ?_,
    (hw _ hh j.1).trans (mul_le_mul_of_nonneg_left h₂ (by positivity)),
    (hw (Lime.outside 𝑶 𝑪) ?_ j.1).trans (mul_le_mul_of_nonneg_left h₃ (by positivity))⟩
  · simp only [one_mul,cost]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  intro v
  unfold Lime.outside
  split
  · exact le_rfl
  exact hh v

end Loam
end Moat
