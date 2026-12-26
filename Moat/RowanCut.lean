module

public import Moat.RowanProject

/-! # A sharp low projection acts on the state and the symbol stays smooth
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Rowan
open Moat.Mirror Moat.Spectral Moat.Skein Moat.Aegis
open Moat.Chords
open Moat.Ginkgo (send both transport cubic coeff weightedSum square)
variable {L : ℕ} [NeZero L] {I : Type} [Fintype I] [Nonempty I]
    {S : Finset (Site L)} {r a σ : ℝ} {ψ : Wave (Site L)}
    {Y P : Site L → Site L → Site L → Wave (Space I (Site L))}
    {F : Site L → Site L → Wave (Space I (Site L))}
    {T : Verbena.Four L (Wave (Space I (Site L)))}
local notation "𝑲" => Site L
local notation "𝑿" => Wave (Space I (Site L))
local notation "𝑯" => main I r S
local notation "𝑽" => volume L
set_option maxHeartbeats 1000000

variable {i : I}
local notation "𝑨" => send (fun _ _ => 1) P


def low (S : Finset 𝑲) (k : 𝑲) : ℝ := if k ∈ S then 1 else 0

def Clear (S : Finset 𝑲) {E : Type} [Zero E] (P : 𝑲 → 𝑲 → 𝑲 → E) :=
  ∀ k u l v, P k u (l+v) ≠ 0 → k ∉ S ∧ u ∉ S ∧ (l ∉ S ∨ v ∉ S)

theorem cut (hc : Clear S P) (r : ℝ) (ψ : Wave 𝑲) :
    Ginkgo.pairing 𝑨 (kept I r S ψ) / (L:ℝ) / 𝑽 =
      Ginkgo.four r (send (both (low S)) P) ψ := by
  unfold Ginkgo.four Ginkgo.pairing Ginkgo.total
  refine congrArg (fun a : ℝ => a/(L:ℝ)/𝑽) ?_
  refine sum_congr rfl fun k _ => sum_congr rfl fun u _ =>
    sum_congr rfl fun l _ => sum_congr rfl fun v _ => ?_
  by_cases hp : P k u (l+v) = 0
  · simp [send,hp]
  obtain ⟨hk,hu,h⟩ := hc k u l v hp
  by_cases hl : l ∈ S
  · have hv := h.resolve_left (not_not.mpr hl)
    simp [send,kept,visible,low,both,hk,hu,hl,hv]
  by_cases hv : v ∈ S <;> simp [send,kept,visible,low,both,hk,hu,hl,hv]

theorem four (hr : 1 < r) (hσ : 0 < σ)
    (hc : Clear S P) (hs : ∀ k u p, P k u p ≠ 0 → σ^2 ≤ height u^2) (ψ : Wave 𝑲) :
    (∑ k, (⟪cubic 𝑯 (coeff σ 𝑨) k,(g (momentum k):ℂ) • selected I r S ψ k⟫_ℂ).re) =
      Ginkgo.four r (send (both (low S)) P) ψ := by
  refine (realized hr hσ ?_ ψ).trans (cut hc r ψ)
  intro k u l v hn
  have hp := hs k u (l+v) (fun h => hn (by simp [send,h]))
  unfold square
  linarith only [hp,sq_nonneg (height k),sq_nonneg (height l),sq_nonneg (height v)]

end Rowan
end Moat
