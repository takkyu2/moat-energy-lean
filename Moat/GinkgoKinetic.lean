module

public import Moat.GinkgoRealize

/-! # The transferred energy test on the original hard-core state
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ginkgo
open Moat.Mirror Moat.Spectral Moat.Skein Moat.Aegis
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {k u l p v P : Site L} {r a σ : ℝ} {S : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑿" => Wave (Space I (Site L))
local notation "𝑽" => volume L
local notation "𝑲" => Site L

open Moat.Chords
variable {B G : Site L → Site L → Site L → Site L → E}
    {F : Site L → Site L → Site L → Site L → ℝ}
set_option maxHeartbeats 800000

variable [Nonempty I] {A : Site L → Site L → Site L → Site L → Wave (Space I (Site L))}
local notation "𝑯" => main I r S
variable {D U : Site L → Site L → Site L → Wave (Space I (Site L))}
    {J : Site L → Site L → Wave (Space I (Site L))} {f : Site L → ℝ} {i : I}
local notation "𝑨" => send (both f) U
local notation "𝑫" => (D-transport r i f U)
local notation "𝕐" => (combined 𝑯 J (PairLog.coefficient σ 𝑫) - cubic 𝑯 (coeff σ 𝑨))

theorem joint (hψ : Fits .hard ψ) (hr : 1 < r) (hσ : 0 < σ)
    (hj : ∀ k p, J k p ≠ 0 → p ∉ S)
    (hd : Skein.Off S 𝑫) (h₃ : ∀ k u v, 𝑫 k u v ≠ 0 → σ^2 ≤ PairLog.sumSq k u v)
    (hb : Off S 𝑨) (h₄ : ∀ k u l v, 𝑨 k u l v ≠ 0 → σ^2 ≤ square k u l v) :
    (∑ k, (⟪𝕐 k,(g (momentum k):ℂ) • record I r (mode k ψ)⟫_ℂ).re) =
      Skein.direct r J ψ + three r D ψ := by
  simp only [Pi.sub_apply,inner_sub_left,Complex.sub_re,sum_sub_distrib]
  rw [Skein.realize hr hσ hj hd h₃,realize hr hσ hb h₄,move hψ hr i f U D,add_sub_assoc]

theorem kinetic (ha : 0 ≤ a) (hψ : Fits .hard ψ) (hr : 1 < r) (hσ : 0 < σ)
    (hj : ∀ k p, J k p ≠ 0 → p ∉ S)
    (hd : Skein.Off S 𝑫) (h₃ : ∀ k u v, 𝑫 k u v ≠ 0 → σ^2 ≤ PairLog.sumSq k u v)
    (hb : Off S 𝑨) (h₄ : ∀ k u l v, 𝑨 k u l v ≠ 0 → σ^2 ≤ square k u l v) :
    |Skein.direct r J ψ + three r D ψ| ≤
      √(PairLog.expense a 𝕐) * √(Truncated.cost a ψ) := by
  rw [←joint hψ hr hσ hj hd h₃ hb h₄]
  refine (PairLog.dual_bound ha _ (fun k => record I r (mode k ψ))).trans_eq ?_
  simp only [preserve I hr,Truncated.cost]

end Ginkgo
end Moat
