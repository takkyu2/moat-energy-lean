module

public import Moat.SeaweedFit

/-! # The high-frequency joint dual bound with retained contact and no occupation cap
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Seaweed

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


variable {C' : Skein.Symbol L K} {b₁ A₁ G₁ J₁ t : ℝ}
    {Y₀ : Site L → Site L → Site L → Wave (Space I (Site L))}
    {D₁ : Site L → Wave (Site L)}
local notation "𝓗" => (Verbena.remainder e d B D M 𝑯 U R Q)
local notation "𝓔" => (r*directPrice a F + r^2*PairLog.weighted a σ Y +
    r^3*weightedSum a σ T + Verbena.lossFactor a*𝓗)
local notation "𝓦" => (combined 𝑯 F (PairLog.coefficient σ Y) - cubic 𝑯 (coeff σ T))
set_option maxHeartbeats 2200000
theorem estimate (hr : 1 < r) (hr' : r ≤ 2) (ha : 0 ≤ a) (hb : 0 < b₁)
    (hd : 0 < d) (hl : Atlas.step L ≤ d) (he : 0 < e) (he' : e ≤ 1)
    (hA : Skein.Wide d B 6 A) (hC : Skein.Wide d D 8 C) (hG : Verbena.Wide d M 12 G)
    (hf : Skein.build A U = pad F)
    (hv : Skein.build C R = Skein.bulk (PairLog.coefficient σ Y))
    (ht : Verbena.build G Q = Verbena.bulk (coeff σ T))
    (hs : ∀ k p q l, T k p q l = T k p l q)
    (hC' : Skein.Wide d D 8 C')
    (hv' : Skein.build C' R = Skein.bulk (PairLog.coefficient σ (Y-Y₀)))
    (h₀ : ∀ k p, F k p ≠ 0 → height k ≤ t)
    (h₁ : fit r σ S D₁ Y₀ A₁ G₁)
    (h₂ : excess r σ (Y-Y₀) T ≤ J₁) (ψ : Wave 𝑲) :
    |∑ k, (⟪𝓦 k,(g (momentum k):ℂ) • Rowan.selected I r S ψ k⟫_ℂ).re| ≤
      √(mark r b₁ A₁ G₁ t J₁ (Verbena.lossFactor a*𝓗) 𝓔) * √(Nettle.expense b₁ ψ D₁) := by
  have hh := Aegis.main_gram I hr S
  have hc := Verbena.wide_bill hh hr.le hr' ha hd hl he he' hA hC hG hf hv ht hs
  have hq := shift hh hr.le hr' hd hl he he' hA hC' hG hf hv' ht hs
  have hx := hq.trans (limit (R:=R) (U:=U) (Q:=Q) (S:=S) (d:=d) ha hr h₀ he
    hA.nonneg hC.nonneg hG.nonneg h₂)
  obtain ⟨K₀,hk,Z,hz,hw,hu⟩ := h₁
  refine Seaweed.dual hr ha hb hc hk hz hw hu ?_ ψ
  change ∑ x, ‖(Nettle.response S 𝓦 -
    Nettle.response S (combined 𝑯 0 (PairLog.coefficient σ Y₀))) x‖^2 ≤ _
  rw [difference,subtract]
  exact (pl S _).trans hx

end Seaweed
end Moat
