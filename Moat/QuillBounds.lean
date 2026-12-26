module

public import Moat.QuillSupport

/-! # Angular margins and explicit derivative cost of the direct channel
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

theorem weaken (s : Mesh L z) (hW : Sheets z.α z.θ z.totalWidth A 𝕎)
    (hQ : Reads z.α z.θ z.totalWidth z.angle 𝕎 𝔽) :
    Sheets z.α z.gapLimit z.totalWidth A 𝕎 ∧ Reads z.α z.gapLimit z.totalWidth z.angle 𝕎 𝔽 := by
  have he (o : Bool) (P k l : Site L)
      (hp : Compass.Pair z.α z.θ z.totalWidth o P k l) :
      Compass.Pair z.α z.gapLimit z.totalWidth o P k l := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hp
    exact ⟨h₁,h₂,h₃,h₄.trans (by linarith only [s.margin]),
      h₅.trans (by linarith only [s.margin]),h₆⟩
  constructor
  · intro P hv
    obtain ⟨o,k,l,hh,ha⟩ := hW P hv
    exact ⟨o,k,l,he o P k l hh,ha⟩
  intro P v i j hp hv
  obtain ⟨o,k,l,hh,ha⟩ := hQ P v i j hp hv
  exact ⟨o,k,l,he o P k l hh,ha⟩

def directCost (z : Size) := Tray.directCost 6 (2*normLow (2*z.α) z.w) z.wide

theorem direct (s : Mesh L z) (hz : Plateau.Window z.s z.p z.ε Z)
    (hf : Tray.Soft z.d 1 8 f) (hf' : Tariff.Supported (2*z.α) z.B z.w f) :
    Skein.Regular z.d (directCost z) 6 (Stem.table 𝝌 f (Stem.mean 𝜇 𝑯)) := by
  have ht : z.u ≤ 1 := by linarith only [s.top]
  have hα := s.grid.angle
  have hi := Vane.low_diff (by positivity : 0 < 2*z.α) s.angle s.width
    s.move ht s.step s.smooth 8 z.B
  have hw := s.narrow.le.trans s.wide
  have hl : z.B*z.w + 4*(6:ℕ)*Atlas.step L ≤ z.wide := by
    have hb := s.broad
    norm_num at hb ⊢
    linarith only [hb,Atlas.step_pos L]
  have hχ := Vane.soft hz s.move ht s.step s.smooth 8
  exact Tray.direct hw s.enough (by unfold normLow;positivity) hl
    (fun k hk => (hf'.2 k hk).2)
    (fun g hg x => (hχ g hg x).shorter (by decide))
    (fun g hg x => (hf g hg x).shorter (by decide))
    (fun g hg x => (hi g hg x).shorter (by decide))

end Quill
end Moat
