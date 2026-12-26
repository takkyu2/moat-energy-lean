module

public import Moat.SeaweedHigh
public import Moat.AzaleaBound

/-! # The low-frequency contribution still uses the ordinary truncated norm
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Seaweed

open Moat.Azalea
open Moat.Mirror Moat.Flux Moat.Skein
variable {L : ℕ} [NeZero L] {I J K X E : Type} [Fintype I] [Fintype J] [Fintype K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d B C D a r σ e b : ℝ} {n : ℕ}
    {A : Symbol L J} {F : Symbol L K}
local notation "𝑽" => volume L


variable [Nonempty I] {S : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑿" => Wave (Space I (Site L))
local notation "𝑯" => Aegis.main I r S
local notation "𝑯₀" => Aegis.main I r (∅ : Finset (Site L))
variable {T : Input L K (Wave (Space I (Site L)))}
    {G : Site L → Site L → Site L → Wave (Space I (Site L))}

variable {P : Type} [Fintype P] {D₀ M₀ : ℝ}
    {Y : Input L P (Wave (Space I (Site L)))}
    {U : Input L J (Wave (Space I (Site L)))}
    {Z : Symbol L P} {H : Site L → Site L → Wave (Space I (Site L))}
    {V : Site L → Site L → Wave (Space I (Site L))}
    {m : Site L → Site L → ℝ}
local notation "𝔾" => (G+outgoing m V)
local notation "𝑴" => (fun k p => 1-m k p)
local notation "𝓛" => outgoing 𝑴 V

variable {W W₁ : Type} [Fintype W] [Fintype W₁] {b₀ M₁ : ℝ}
    {J₀ : Skein.Symbol L W} {T₀ : Skein.Input L W (Wave (Space I (Site L)))}
    {G₁ : Verbena.Symbol L W₁} {Q₁ : Verbena.Input L W₁ (Wave (Space I (Site L)))}
    {P₁ : Site L → Site L → Site L → Wave (Space I (Site L))} {i₀ : I}
local notation "𝓝₁" => (Ginkgo.transport r i₀ (Rowan.low S) P₁)
local notation "𝔗" => (Hemp.send r i₀ S P₁)
local notation "𝑨" => (Ginkgo.send (fun _ _ => 1) P₁)
local notation "𝓓" => (2*(b₀+(D+D₀)))
local notation "𝓗" => (Verbena.lossFactor a*Verbena.remainder e d B 𝓓 M₁ 𝑯 Y
  (Azalea.append T₀ (Azalea.append U T)) Q₁)
local notation "𝓑" => (r*directPrice a H +
  r^2*(PairLog.weighted a σ (𝔗+𝔾) + r*Ginkgo.weightedSum a σ 𝑨) + 𝓗)
set_option maxHeartbeats 1500000

variable {b₁ A₁ G₀ J₁ t₁ : ℝ} {D₁ : Site L → Wave (Site L)}
set_option maxHeartbeats 2400000
theorem bound (hr : 1 < r) (hr' : r ≤ 2) (ha : 0 ≤ a) (hσ : 0 < σ) (hd : 0 < d)
    (hl : Atlas.step L ≤ d) (he : 0 < e) (he' : e ≤ 1)
    (hf : ∀ k p, H k p ≠ 0 → k ∉ S ∧ p ∉ S) (hg : Off S G)
    (hk : ∀ k p q, G k p q ≠ 0 → σ^2 ≤ PairLog.sumSq k p q)
    (hm : ∀ k p, m k p ≠ 0 → k ∉ S ∧ p ∉ S)
    (hw : ∀ P q, V P q ≠ 0 → q ∉ S ∧ σ^2 ≤ Chords.height q^2)
    (hZ : Regular d B 6 Z) (hA : Regular d D 8 A) (hF : Regular d D₀ 8 F)
    (hz : build Z Y = pad H) (hu : build A U = bulk (PairLog.coefficient σ G))
    (ht : build F T = bulk (PairLog.coefficient σ (outgoing m V)))
    {Z₀ : Symbol L K} (h₀ : Regular d M₀ 8 Z₀)
    (ht₀ : build Z₀ T = bulk (PairLog.coefficient σ 𝓛))
    (hc : Rowan.Clear S P₁) (hs : ∀ k u p, P₁ k u p ≠ 0 → σ^2 ≤ Chords.height u^2)
    (ht₁ : Skein.Off S 𝓝₁)
    (hJ : Skein.Wide d b₀ 8 J₀) (hG : Verbena.Wide d M₁ 12 G₁)
    (hT : build J₀ T₀ = bulk (PairLog.coefficient σ 𝔗))
    (ht₂ : Verbena.build G₁ Q₁ = Verbena.bulk (Ginkgo.coeff σ 𝑨))
    (hψ : Fits .hard ψ)
    (hb : 0 < b₁) (h₅ : ∀ k p, H k p ≠ 0 → Chords.height k ≤ t₁)
    (h₆ : fit r σ S D₁ G A₁ G₀) (h₇ : excess r σ (𝔗+outgoing m V) 𝑨 ≤ J₁) :
    |direct r H ψ + three r G ψ| ≤
      price r b₁ A₁ G₀ t₁ J₁ 𝓗 𝓑 (small a r d M₀ T) (Nettle.expense b₁ ψ D₁)
        (Truncated.cost a ψ) := by
  have hlow (k p q : Site L) (hx : 𝓛 k p q ≠ 0) : σ^2 ≤ PairLog.sumSq k p q := by
    have hv : V (k+p) q ≠ 0 := fun h => hx (by simp [h,outgoing])
    exact (hw _ _ hv).2.trans
      (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hx (k p q : Site L) (hx : 𝔾 k p q ≠ 0) :
      (k ∉ S ∧ p ∉ S ∧ q ∉ S) ∧ σ^2 ≤ PairLog.sumSq k p q := by
    by_cases hh : G k p q = 0
    · have hv : V (k+p) q ≠ 0 := fun h => hx (by simp [hh,h,outgoing])
      have hm' := hm k p (fun h => hx (by simp [hh,h,outgoing]))
      exact ⟨⟨hm'.1,hm'.2,(hw _ _ hv).1⟩,(hw _ _ hv).2.trans
        (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))⟩
    exact ⟨hg _ _ _ hh,hk _ _ _ hh⟩
  have hbuild : build (Azalea.append A F) (Azalea.append U T) =
      bulk (PairLog.coefficient σ 𝔾) := by rw [Azalea.build_append,hu,ht,Azalea.add_bulk]
  let O : Symbol L J := fun w j => 0*A w j
  have hO : Regular d D 8 O := hA.scale (by simp)
  have hv : build (Azalea.append O F) (Azalea.append U T) =
      bulk (PairLog.coefficient σ (𝔾-G)) := by
    rw [Azalea.build_append,ht,add_sub_cancel_left]
    have hz : build O U = 0 := by
      funext w
      simp [O,build]
    rw [hz,zero_add]
  rw [Azalea.split hψ r m V G,←add_assoc,price]
  exact (abs_add_le ..).trans (add_le_add
    (Seaweed.high ha hψ hr hr' hσ hf (fun _ _ _ h => (hx _ _ _ h).1)
      (fun _ _ _ h => (hx _ _ _ h).2) hc hs ht₁ hd hl he he' hZ (Azalea.regular hA hF)
      hJ hG hz hbuild hT ht₂ (Azalea.regular hO hF) hv hb h₅ h₆
      (by rwa [add_sub_cancel_left]))
    (Azalea.low hr ha hσ hd hlow h₀ ht₀ ψ))

end Seaweed
end Moat
