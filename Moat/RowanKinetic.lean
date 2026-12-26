module

public import Moat.RowanCut
public import Moat.RowanThree

/-! # The quartic coefficient needs no low cut on either free leg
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

variable {J K N : Type} [Fintype J] [Fintype K] [Fintype N]
    {B D M d e : ℝ} {A : Skein.Symbol L J} {C : Skein.Symbol L K} {G : Verbena.Symbol L N}
    {U : Skein.Input L J (Wave (Space I (Site L)))} {R : Skein.Input L K (Wave (Space I (Site L)))}
    {Q : Skein.Input L N (Wave (Space I (Site L)))}
local notation "𝑫" => (Y-transport r i (low S) P)
local notation "𝑾" => (combined 𝑯 F (PairLog.coefficient σ 𝑫) - cubic 𝑯 (coeff σ 𝑨))


theorem joint (hψ : Fits .hard ψ) (hr : 1 < r) (hσ : 0 < σ)
    (hf : ∀ k p, F k p ≠ 0 → k ∉ S ∧ p ∉ S)
    (hy : Skein.Off S 𝑫) (h₃ : ∀ k u v, 𝑫 k u v ≠ 0 → σ^2 ≤ PairLog.sumSq k u v)
    (hc : Clear S P) (hs : ∀ k u p, P k u p ≠ 0 → σ^2 ≤ height u^2) :
    (∑ k, (⟪𝑾 k,(g (momentum k):ℂ) • selected I r S ψ k⟫_ℂ).re) =
      Skein.direct r F ψ + Skein.three r Y ψ := by
  simp only [Pi.sub_apply,inner_sub_left,Complex.sub_re,sum_sub_distrib]
  rw [original hr hσ hf hy h₃,four hr hσ hc hs,Ginkgo.move hψ hr i (low S) P Y,add_sub_assoc]

theorem kinetic (ha : 0 ≤ a) (hψ : Fits .hard ψ) (hr : 1 < r) (hr' : r ≤ 2) (hσ : 0 < σ)
    (hf : ∀ k p, F k p ≠ 0 → k ∉ S ∧ p ∉ S)
    (hy : Skein.Off S 𝑫) (h₃ : ∀ k u v, 𝑫 k u v ≠ 0 → σ^2 ≤ PairLog.sumSq k u v)
    (hc : Clear S P) (hs : ∀ k u p, P k u p ≠ 0 → σ^2 ≤ height u^2)
    (hd : 0 < d) (hl : Atlas.step L ≤ d) (he : 0 < e) (he' : e ≤ 1)
    (hA : Skein.Regular d B 6 A) (hC : Skein.Regular d D 8 C) (hG : Verbena.Regular d M 12 G)
    (hj : build A U = pad F) (hv : build C R = bulk (PairLog.coefficient σ 𝑫))
    (ht : Verbena.build G Q = Verbena.bulk (coeff σ 𝑨)) :
    |Skein.direct r F ψ + Skein.three r Y ψ| ≤
      √(r*directPrice a F + r^2*PairLog.weighted a σ 𝑫 + r^3*weightedSum a σ 𝑨 +
        Verbena.lossFactor a*Verbena.remainder e d B D M 𝑯 U R Q) * √(Truncated.cost a ψ) := by
  rw [←joint hψ hr hσ hf hy h₃ hc hs]
  refine (dual hr ha S 𝑾 ψ).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  exact Verbena.bill (Aegis.main_gram I hr S) hr.le hr' ha hd hl he he' hA hC hG hj hv ht
    (fun k u l v => by rw [send,send,add_comm l v])

end Rowan
end Moat
