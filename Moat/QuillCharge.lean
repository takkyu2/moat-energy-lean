module

public import Moat.QuillMatrix

/-! # Paying the angular logarithm before summing the two complementary records
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Quill

open Moat.Chords Moat.Shear Moat.Compass Moat.Vane Moat.Spectral
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]
    {Z : Finset (Site L)} {a b c h r D : ℝ} {k p q v : Site L}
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

open Moat.Mirror
variable {ψ : Wave (Site L)} {U : Bool → Mirror.Test I L} {V : Site L → Bool × J → Op I (Site L)}
    {β Y : ℝ}

def radialPrice (a : ℝ) (z : Size) (f : Site L → ℝ) (o : Bool) :=
  (1+z.ε)^3*∑ k, Flux.charge a z.σ z.w z.α k * Tariff.loss (2*z.α) z.B z.w
    (Tray.distribution (Cloud.part L z.u) 8) f o k

theorem tally (s : Mesh L z) (hz : Plateau.Window z.s z.p z.ε Z) (ha : 0 ≤ a)
    (hY : ∀ o, radialPrice a z f o ≤ Y) (j : Bool × J) :
    Flux.tally (Flux.charge a z.σ z.w z.α) 𝔽 j ≤ Y := by
  have hα := s.grid.angle
  have he (k : Site L) : 0 ≤ Flux.charge a z.σ z.w z.α k := by
    obtain ⟨ht,ht'⟩ := transverseMin_pos hα (by linarith only [s.angle]) k
    exact Flux.tariff_pos ha s.width s.tiny s.narrow ht ht' k
  exact (weigh hz (by positivity : 0 < 2*z.α) s.eps s.back s.ready s.small s.drift
    z.B z.w 𝜇 f _ he j.1).trans (hY j.1)

theorem far_side (s : Mesh L z) (hf' : Tariff.Supported (2*z.α) z.B z.w f)
    {j : Bool × J} (hv : 𝔽 j p v ≠ 0) : 10^16*PairLog.radius z.σ v ≤ z.α^2 := by
  have hh : height v ≤ z.B*z.w := (hf'.2 v (high_live hv)).2
  have hb : z.B*z.w ≤ z.wide := by unfold Size.wide; linarith only [s.w_le,s.width]
  exact (mul_le_mul_of_nonneg_left (max_le s.wide (hh.trans hb)) (by norm_num)).trans s.remote

theorem mask_one (k p : Site L) : |𝔪 k p| ≤ 1 := by
  have h₁ := escape_unit 𝒳 8 z.θ (2*z.σ) k
  have h₂ := escape_unit 𝒳 8 z.θ (2*z.σ) p
  simp only [abs_neg,abs_mul,abs_of_nonneg h₁.1,abs_of_nonneg h₂.1]
  exact (mul_le_of_le_one_right h₁.1 h₂.2).trans h₁.2

end Quill
end Moat
