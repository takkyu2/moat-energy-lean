module

public import Moat.SeaweedBound
public import Moat.TansyKinetic

/-! # Joint finite-repulsion estimate with the signed endpoint correction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Seaweed

open Moat.Tansy
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {n : ℕ} {I : Type} [Fintype I]
    {k p q P ζ j : Site L} {o i : Bool} {X Z : Finset (Site L)}
    {t d r C u v R w σ θ e : ℝ} {φ : Momentum → ℝ}
local notation "𝑱" => Bool × Label L
local notation "𝜇" => distribution X n
local notation "𝛥" => (2*(n:ℝ)*u)

open Contour LZ Tiles


open Moat.Balsa
local notation "𝑺" => Duet.tip L
local notation "𝑹" => Balsa.spin L o i
variable {x α B : ℝ}

local notation "𝒇" => displacement X n w φ
local notation "𝒎" => mask X n σ
local notation "𝜂" => (C*(w⁻¹*(12*(2*𝛥))))
set_option exponentiation.threshold 5000

variable {a : ℝ}

open Moat.Skein
variable {A : Bool → Bool → Site L → Site L → (Bool × Axial.Label L) → ℝ}
    {m : Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "𝕏" => screen X n σ a

open Moat.Quill Moat.Spectral
variable {z : Size}
local notation "𝜎" => z.σ
local notation "𝜃" => z.θ
local notation "𝛏" => Vane.escape (Cloud.part L z.u) 8 𝜃 (2*𝜎)
local notation "𝖒" => (fun k p => 𝛏 k*𝛏 p)
local notation "𝖓" => (fun k p => 1-𝛏 k*𝛏 p)
local notation "𝕊" => (edges L (16*z.δ^2) z.h₀)
local notation "𝒳" => (Cloud.part L z.u)
local notation "𝑩" => z.w/(32*C)
local notation "𝑼" => z.α
local notation "𝒲" => (8*(C*z.w))
local notation "𝑭" => (coeff 𝒳 Z 8 z.w 𝑩 𝑼 φ)
local notation "𝑴" => (mergeRows 𝑭)
local notation "𝜹" => (2*((8:ℕ):ℝ)*z.u)

open Moat.Mirror
variable [Nonempty I] {J K : Type} [Fintype J] [Fintype K]
    {H : Site L → Site L → Wave (Space I (Site L))}
    {V : Site L → Site L → Wave (Space I (Site L))}
    {A₁ : Symbol L J} {A₂ : Symbol L K} {B₁ B₂ β : ℝ} {ψ : Wave (Site L)}
    {U : Input L J (Wave (Space I (Site L)))} {Y : Input L K (Wave (Space I (Site L)))}
    {T : Input L (Bool × Axial.Label L) (Wave (Space I (Site L)))}
local notation "𝔇" => (added 𝒳 Z 8 z.w 𝑩 𝑼 φ T)
local notation "𝔪" => (fun k p => -(𝛏 k*𝛏 p))
local notation "𝔊" => (Flux.outgoing 𝔪 V)
local notation "𝔠" => (Flux.outgoing 𝔪 (V+𝔇))
local notation "𝑯" => Aegis.main I r 𝕊

variable {W W₁ : Type} [Fintype W] [Fintype W₁] {b₀ M₁ : ℝ}
    {J₀ : Skein.Symbol L W} {T₀ : Skein.Input L W (Wave (Space I (Site L)))}
    {G₁ : Verbena.Symbol L W₁} {Q₁ : Verbena.Input L W₁ (Wave (Space I (Site L)))}
    {P₁ : Site L → Site L → Site L → Wave (Space I (Site L))} {i₀ : I}
local notation "𝓝₁" => (Ginkgo.transport r i₀ (Rowan.low 𝕊) P₁)
local notation "𝔗" => (Hemp.send r i₀ 𝕊 P₁)
local notation "𝑨" => (Ginkgo.send (fun _ _ => 1) P₁)
local notation "𝓓" => (2*(b₀+(B₁+major z C)))
local notation "𝓗" => (Verbena.lossFactor a*Verbena.remainder e z.d B₂ 𝓓 M₁ 𝑯 Y
  (Azalea.append T₀ (Azalea.append U T)) Q₁)
local notation "𝓑" => (r*directPrice a H +
  r^2*(PairLog.weighted a 𝜎 (𝔗+𝔠) + r*Ginkgo.weightedSum a 𝜎 𝑨) + 𝓗)
local notation "𝓖" => Azalea.small a r z.d (minor z C) T
set_option maxHeartbeats 2300000

variable {b₁ A₃ G₀ J₁ : ℝ} {D₁ : Site L → Wave (Site L)}
set_option maxHeartbeats 2600000
theorem kinetic (s : Mesh L z) (hZ : Frame β Z) (hd : Offset.Tame C φ)
    (hθ : 𝜃 ≤ 1/16) (hσ : 𝜎 ≤ 𝜃^2) (hb : 𝜎 < 𝑩) (hw : 𝒲 ≤ 1/2)
    (hr : 1 < r) (hr' : r ≤ 2) (ha : 0 ≤ a) (he : 0 < e) (he' : e ≤ 1)
    (hf : ∀ k p, H k p ≠ 0 → k ∉ 𝕊 ∧ p ∉ 𝕊) (hg : Off 𝕊 𝔊)
    (hk : ∀ k p q, 𝔊 k p q ≠ 0 → 𝜎^2 ≤ PairLog.sumSq k p q)
    (h₁ : Regular z.d B₁ 8 A₁) (h₂ : Regular z.d B₂ 6 A₂)
    (hy : build A₂ Y = pad H) (hu : build A₁ U = bulk (PairLog.coefficient 𝜎 𝔊))
    (hc : Rowan.Clear 𝕊 P₁) (hs : ∀ k u p, P₁ k u p ≠ 0 → 𝜎^2 ≤ Chords.height u^2)
    (ht₁ : Skein.Off 𝕊 𝓝₁)
    (hJ : Skein.Wide z.d b₀ 8 J₀) (hG : Verbena.Wide z.d M₁ 12 G₁)
    (hT : build J₀ T₀ = bulk (PairLog.coefficient 𝜎 𝔗))
    (ht₂ : Verbena.build G₁ Q₁ = Verbena.bulk (Ginkgo.coeff 𝜎 𝑨))
    (hψ : Fits .hard ψ)
    (hb₁ : 0 < b₁) (h₅ : ∀ k p, H k p ≠ 0 → Chords.height k ≤ z.B*z.w)
    (h₆ : fit r 𝜎 𝕊 D₁ 𝔊 A₃ G₀) (h₇ : excess r 𝜎 (𝔗+Flux.outgoing 𝔪 𝔇) 𝑨 ≤ J₁) :
    |direct r H ψ + three r 𝔊 ψ| ≤
      Seaweed.price r b₁ A₃ G₀ (z.B*z.w) J₁ 𝓗 𝓑 𝓖 (Nettle.expense b₁ ψ D₁)
        (Truncated.cost a ψ) := by
  obtain ⟨h₃,h₄⟩ := Tansy.bounds s hZ hd hθ hσ hb hw
  have hu₁ := Flux.built 𝜎 𝖒 𝑴 T
  have hu₂ := Flux.built 𝜎 𝖓 𝑴 T
  rw [Tansy.source] at hu₁ hu₂
  have id : 𝔠 = 𝔊 + Flux.outgoing 𝖒 (-𝔇) := by
    funext k p q
    simp only [Flux.outgoing,Pi.add_apply,Pi.neg_apply,Complex.ofReal_neg,neg_smul,smul_neg,
      smul_add]
  have hid : Flux.outgoing 𝖒 (-𝔇) = Flux.outgoing 𝔪 𝔇 := by
    funext k p q
    simp only [Flux.outgoing,Pi.neg_apply,Complex.ofReal_neg,neg_smul,smul_neg]
  rw [id]
  exact Seaweed.bound hr hr' ha s.narrow s.step s.wave he he' hf hg hk
    (m:=𝖒) (fun _ _ h => Quill.excluded s (neg_ne_zero.mpr h))
    (fun _ _ h => Tansy.off s hd hb hw h) h₂ h₁ h₃ hy hu hu₁ h₄ hu₂ hc hs ht₁ hJ hG hT ht₂ hψ hb₁ h₅ h₆ (by rwa [hid])

end Seaweed
end Moat
