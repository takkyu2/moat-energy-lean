module

public import Moat.KelpPacket

/-! # Twelve differences of one ordered pair of distinguished legs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Kelp

open Moat.Chords Moat.Spectral Moat.Atlas Moat.Saffron
open Moat.Tray (Ball Sq)
variable {L : ℕ} [NeZero L] {k u l v m P K z : Site L} {o : Bool}
    {C D w t r a b h θ δ x₀ α B σ R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
local notation "𝑿" => Verbena.Index L
local notation "𝑬" => Verbena.Step
local notation "𝜇" => Fennel.kernel L w
variable {ρ χ τ ν : Verbena.Index L → Site L} {x y : Verbena.Index L}
    {H : Axial.Label L → Site L → ℝ}
set_option maxHeartbeats 900000
set_option exponentiation.threshold 6000

open Moat.Verbena (last)
local notation "𝑫" => (fun m => Dill.blend (Cloud.part L t) 12 (Dill.raw C w θ β o m))
local notation "𝑨" => (𝑲 × 𝑱)
variable {Q : Site L → Site L × Axial.Label L → E}

variable {A : Family L}
local notation "𝓦₀" => packet a 𝜇 W 𝑫 H
local notation "𝘾" => (4^12*(4^12*C^2))
local notation "𝓒" => ((scale a W)^2*𝘾)
local notation "𝕮" => (10*𝓒)
local notation "𝕯" => (220*𝓒)

theorem mixed (hw : 0 < w) (hw' : w ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(w/100*L))
    (ht : 0 < t) (ht' : t ≤ 1) (hs : 64 ≤ d*(t*L))
    (hp : ∀ k, (∑ j, (H j k)^2) ≤ 1) (hb : Dill.Tame C β)
    (hρ : Good ρ) (hχ : Good χ) (m : 𝑲) (x : 𝑿) :
    At 𝑬 d (Ball 𝓒) 12 (fun y j => 𝓦₀ y.1 (ρ y) (χ y) (m,j)) x := by
  have hf : At 𝑬 d (Sq (4^12*C^2)) 12 (fun y => 𝑫 m (ρ y) (χ y)) x := by
    refine Saffron.blend ht ht' hd hs (fun k u => ?_) hρ.1 hχ.1 12 x
    unfold Dill.raw
    split
    · unfold Dill.sample
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb.bound _) 2
    simp [sq_nonneg]
  have hj := kernel hw hw' hd hh hp hρ.2 x
  exact ((hf.factor hj).scale_vector (scale a W)).ball_up (by rw [mul_one])

theorem three {A : Family L}
    (hp : ∀ {ρ χ : 𝑿 → 𝑲}, Good ρ → Good χ →
      At 𝑬 d (Ball B) 12 (fun y j => A y.1 (ρ y) (χ y) (m,j)) x)
    (hρ : Good ρ) (hχ : Good χ) (hτ : Good τ) (hν : Good ν) :
    At 𝑬 d (Ball (10*B)) 12 (fun y j =>
      Ginkgo.inside (fun k u _ _ => A y.1 k u) (ρ y) (χ y) (τ y) (ν y) (m,j)) x := by
  have h₁ := (hp hρ hχ).add (hp hρ hτ) (fun _ _ => Tray.ball_add)
  exact (h₁.add (hp hρ hν) (fun _ _ => Tray.ball_add)).ball_up (le_of_eq (by ring))

theorem twelve {A : Family L}
    (hp : ∀ {ρ χ : 𝑿 → 𝑲}, Good ρ → Good χ →
      At 𝑬 d (Ball B) 12 (fun y j => A y.1 (ρ y) (χ y) (m,j)) x) :
    At 𝑬 d (Ball (220*B)) 12 (fun y j => arrange A y (m,j)) x := by
  have h₁ := last_good L
  have h₂ := second_good L
  have h₃ := third_good L
  have h₄ := fourth_good L
  have b₁ := three hp h₁ h₂ h₃ h₄
  have b₂ := three hp h₂ h₃ h₄ h₁
  have b₃ := three hp h₃ h₄ h₁ h₂
  have b₄ := three hp h₄ h₁ h₂ h₃
  have ha := b₁.add b₂ (fun _ _ => Tray.ball_add)
  have hb := ha.add b₃ (fun _ _ => Tray.ball_add)
  exact (hb.add b₄ (fun _ _ => Tray.ball_add)).ball_up (le_of_eq (by ring))

end Kelp
end Moat
