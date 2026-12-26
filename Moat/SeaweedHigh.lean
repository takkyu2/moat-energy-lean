module

public import Moat.SeaweedEstimate
public import Moat.BroomHigh

/-! # Lifting the joint estimate to the direct and trimer tests
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Seaweed

open Moat.Mirror Moat.Spectral Moat.Skein Moat.Aegis
open Moat.Chords
open Moat.Rowan (low Clear)
open Moat.Azalea (append)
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

variable {W : Type} [Fintype W] {b : ℝ}
    {J₀ : Skein.Symbol L W} {T₀ : Skein.Input L W (Wave (Space I (Site L)))}
local notation "𝓝₁" => (transport r i (low S) P)
local notation "𝔗" => (Hemp.send r i S P)
local notation "𝑫" => (𝔗 + Y)
local notation "𝓓" => (2*(b+D))
local notation "𝓗" => (Verbena.lossFactor a*Verbena.remainder e d B 𝓓 M 𝑯 U (append T₀ R) Q)

variable {C' : Skein.Symbol L K} {b₁ A₁ G₁ J₁ t : ℝ}
    {Y₀ : Site L → Site L → Site L → Wave (Space I (Site L))}
    {D₁ : Site L → Wave (Site L)}
local notation "𝓔" => (r*directPrice a F + r^2*(PairLog.weighted a σ 𝑫 + r*weightedSum a σ 𝑨) + 𝓗)
set_option maxHeartbeats 1700000
theorem high (ha : 0 ≤ a) (hψ : Fits .hard ψ) (hr : 1 < r) (hr' : r ≤ 2) (hσ : 0 < σ)
    (hf : ∀ k p, F k p ≠ 0 → k ∉ S ∧ p ∉ S)
    (hy : Skein.Off S Y) (h₃ : ∀ k u v, Y k u v ≠ 0 → σ^2 ≤ PairLog.sumSq k u v)
    (hc : Clear S P) (hs : ∀ k u p, P k u p ≠ 0 → σ^2 ≤ height u^2)
    (ht₀ : Skein.Off S 𝓝₁)
    (hd : 0 < d) (hl : Atlas.step L ≤ d) (he : 0 < e) (he' : e ≤ 1)
    (hA : Skein.Regular d B 6 A) (hC : Skein.Regular d D 8 C)
    (hJ : Skein.Wide d b 8 J₀) (hG : Verbena.Wide d M 12 G)
    (hj : build A U = pad F) (hv : build C R = bulk (PairLog.coefficient σ Y))
    (hT : build J₀ T₀ = bulk (PairLog.coefficient σ 𝔗))
    (ht : Verbena.build G Q = Verbena.bulk (coeff σ 𝑨))
    (hC' : Skein.Regular d D 8 C')
    (hv' : build C' R = bulk (PairLog.coefficient σ (Y-Y₀)))
    (hb : 0 < b₁) (h₀ : ∀ k p, F k p ≠ 0 → height k ≤ t)
    (h₁ : fit r σ S D₁ Y₀ A₁ G₁)
    (h₂ : excess r σ (𝔗+(Y-Y₀)) 𝑨 ≤ J₁) :
    |Skein.direct r F ψ + Skein.three r Y ψ| ≤
      √(mark r b₁ A₁ G₁ t J₁ 𝓗 𝓔) * √(Nettle.expense b₁ ψ D₁) := by
  have hv₀ : 𝑫 = Y-𝓝₁ := by rw [Hemp.send,sub_eq_add_neg,add_comm]
  have hx (k u v : 𝑲) (hh : 𝑫 k u v ≠ 0) :
      (k ∉ S ∧ u ∉ S ∧ v ∉ S) ∧ σ^2 ≤ PairLog.sumSq k u v := by
    by_cases hn : Y k u v = 0
    · have hp : 𝔗 k u v ≠ 0 := fun h => hh (by simp only [Pi.add_apply,h,hn,zero_add])
      obtain ⟨p,hp'⟩ := Hemp.active hp
      refine ⟨ht₀ k u v (fun h => hp (by simp only [Hemp.send,Pi.neg_apply,h,neg_zero])),?_⟩
      unfold PairLog.sumSq
      linarith only [hs k u p hp',sq_nonneg (height k),sq_nonneg (height v)]
    exact ⟨hy k u v hn,h₃ k u v hn⟩
  have hcw := hC.wide
  have hm := (hJ.mono (le_add_of_nonneg_right hcw.nonneg)).append
    (hcw.mono (le_add_of_nonneg_left hJ.nonneg))
  have hb₀ : build (append J₀ C) (append T₀ R) = bulk (PairLog.coefficient σ 𝑫) := by
    rw [Azalea.build_append,hT,hv,Azalea.add_bulk]
  have hm' := (hJ.mono (le_add_of_nonneg_right hC'.nonneg)).append
    (hC'.wide.mono (le_add_of_nonneg_left hJ.nonneg))
  have hb' : build (append J₀ C') (append T₀ R) = bulk (PairLog.coefficient σ (𝑫-Y₀)) := by
    rw [Azalea.build_append,hT,hv',Azalea.add_bulk,add_sub_assoc]
  rw [←add_sub_assoc] at h₂
  rw [hv₀] at hx hb₀ hb' h₂ ⊢
  rw [←Rowan.joint hψ hr hσ hf (fun _ _ _ h => (hx _ _ _ h).1)
    (fun _ _ _ h => (hx _ _ _ h).2) hc hs]
  rw [mul_add (r^2),←mul_assoc (r^2) r,←pow_succ,←add_assoc]
  exact estimate hr hr' ha hb hd hl he he' hA.wide hm hG hj hb₀ ht
    (fun k u l v => by rw [send,send,add_comm l v]) hm' hb' h₀ h₁ h₂ ψ

end Seaweed
end Moat
