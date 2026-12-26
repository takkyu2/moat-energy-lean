module

public import Moat.TariffTuning

/-! # The common sharp budget for the constructed lists
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tariff
open MeasureTheory Moat.Contour Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k q : Site L} {e : Arc}
    {α δ ε η A B C d ρ w a b c r t x y z u v : ℝ}
open Moat.Chords Moat.Shear Moat.Spectral Moat.Fiber Moat.Sill
variable {m f μ : Site L → ℝ} {o : Bool} {Z Y W : Finset (Site L)}
    {s D R : ℝ}
local notation "𝒴" => Aperture.disk L r
local notation "𝒲" => Aperture.disk L (r+16*s)

variable {τ : ℝ}

def law (L : ℕ) [NeZero L] (δ w : ℝ) := Ray.law (Cloud.part L (δ*w))

theorem budget (hα : 0 < α) (hα' : α ≤ 1) (hB : 0 < B) (hη : 0 < η)
    (he : 0 ≤ ε) (ht : Tune α B η δ ρ τ) (hw : 0 < w) (hw' : w ≤ τ)
    (hl : step L ≤ w) (hm : 4*step L ≤ ρ*w) (hz : Plateau.Window s r ε Z)
    (hr : 2*(r+16*s) ≤ ε*α) (hf : Supported α B w f) (hb : B*w < d) :
    let H := low (L:=L) α B w
    let F := high α B w 𝒴 𝒲 (law L δ w) f
    (∀ o k, |H o k| ≤ α⁻¹/w) ∧
    (∀ o, area (H o) ≤ price η ε*Moat.volume L/w) ∧
    (∀ o, Receiver.inside d (F o)) ∧
    (∀ o, ∑ j, area (F o j) ≤ price η ε*w*Moat.volume L) ∧
    (∀ o k, ∑ j, (F o j k)^2 ≤ checkBound α/2) := by
  obtain ⟨hM,hw₀,hd,hd',hs⟩ := configured hα hB ht hw hw' hl hm
  have hp : ∀ t, 0 ≤ law L δ w t := Ray.law_nonneg _
  have h₀ := mul_pos hd.1 hw
  have h₁ : ∑ t, law L δ w t = 1 := (Ray.spread h₀ hd').1
  have h₂ : ∀ t, law L δ w t ≠ 0 → gap t 0 ≤ δ*w := Ray.contains h₀ hd'
  exact ⟨low_bound hα hα' hw,low_sum hM (hs false) hη ht.1.le he,
    high_inside hf hb _ _ _,high_sum hz he hr hM (hs true) hη hw₀ hd hf hp h₁ h₂,
    high_sq hz he hr hα hα' hw h₂ hd.2.2.1 hf hp h₁⟩

end Tariff
end Moat
