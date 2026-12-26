module

public import Moat.SeaweedMesh
public import Moat.FloretFrames
public import Moat.ElmMeasured
public import Moat.BrambleActual

/-! # Cost of the measured flux with the contact correction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Seaweed
def added {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (z : Quill.Size) (W : Finset (Site L)) (C : ℝ) (φ : Momentum → ℝ)
    (T : Skein.Input L (Bool × Axial.Label L) E) :=
  Flux.outgoing (fun k p => -(Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) k *
    Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) p))
    (Tansy.added (Cloud.part L z.u) W 8 z.w (z.w/(32*C)) z.α φ T)


open Moat.Sap
open Moat.Furrow

open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.EdgeMask Moat.Vane Moat.Quill
variable {L : ℕ} [NeZero L] {Z Y W X : Finset (Site L)}
    {α θ T β ε b t D d u s A : ℝ} {f m : Site L → ℝ} {n : ℕ}
    {k q : Site L} {o : Bool} {z : Size}
local notation "𝚫" => (2*(n:ℝ)*u)

local notation "𝒳" => Cloud.part L z.u
local notation "𝒴" => Aperture.disk L z.p
local notation "𝒲" => Aperture.disk L (z.p+16*z.s)
local notation "𝑭" => Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2)
local notation "𝑮" => broad (Cloud.part L z.u) 8 (3*z.α)
local notation "𝜑" => ratio (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2)
local notation "𝜆" => Vane.radial (Cloud.part L z.u) 8 (2*z.σ)

open Moat.Patchwork
variable {v R : ℝ}
local notation "𝑬" => expand Y z.t (broad (Cloud.part L z.u) 8 (3*z.α))
local notation "𝑺" => Sill.send (2*z.α) Z (Aperture.disk L z.p)
    (expand Y z.t (broad (Cloud.part L z.u) 8 (3*z.α)))
local notation "𝑷" => Axial.mask W Y (z.θ/32) z.t
local notation "𝑨" => (1+z.ε)

open Moat.Mirror Moat.Axial Moat.Receiver
variable {I H : Type} [Fintype I] [Fintype H] [Nonempty I]
    {a c g₀ r h K Y₀ β₀ : ℝ} {ψ : Wave (Site L)} {Q : Bool → H → Site L → ℝ}
    {f₀ : Site L → ℝ} {i j l i₀ j₀ l₀ : I} {h₀ : 0 < g₀} {hc : 0 < c}
local notation "𝑉" => volume L
local notation "𝒮" => Spectral.edges L (16*z.δ^2) z.h₀
variable {t₀ : ℝ} {χ : Site L → ℝ}
    {V' : Site L → Bool × Axial.Label L → Op I (Site L)}
local notation "𝓏" => capSize z t₀
local notation "𝑪" => Axial.clip W (z.θ/32) t₀
local notation "𝖊" => Furrow.shield W 𝓏 β
local notation "𝖇" => Furrow.probe W 𝓏
local notation "𝜇" => Tray.distribution (Cloud.part L z.u) 8
local notation "𝑯" => Tariff.low (2*z.α) z.B z.w
local notation "𝑸" => Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8)
    (Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2))
local notation "𝝌" => Vane.window (Cloud.part L z.u) 8 Z (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s))
local notation "𝝃" => Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ)
local notation "𝒈" => (fun k : Site L => Tariff.band k * Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2) k)

variable {V : Site L → Bool × Axial.Label L → Op I (Site L)}
local notation "𝔽" => Receiver.byAxis (Axial.Label L) (Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8)
    (Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2)))

local notation "𝕎" => Tray.run (Cloud.part L z.u)
    (Receiver.fold (Patchwork.lift (2*z.α) (constant z W) (Patchwork.couple (Axial.mask W Y (z.θ/32) z.t)
      (Sill.send (2*z.α) Z (Aperture.disk L z.p) (EdgeMask.expand Y z.t (broad (Cloud.part L z.u) 8 (3*z.α))))))) 8
local notation "𝔪" => (fun k p : Site L => -(Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) k *
    Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) p))

variable {τ h' E G κ : ℝ} {N n₀ j₁ m₁ : ℕ}
local notation "𝒯" => Trellis.Widths L h' z.u τ (z.B*z.w/4) (3*z.σ) z.t j₁ n₀ m₁
local notation "𝓚" => Trellis.charge L N j₁ n₀ m₁ (2*z.α) (1+z.ε) Conduit.frameBudget κ E z.t
    h' z.u τ (z.B*z.w/4) (3*z.σ) (kinetic ψ)

variable {B₀ : ℝ}
local notation "𝕯" => (Mirror.fee I r * (Beacon.rowCost*(v*(3*z.σ)))/g₀ + 1/β^2)

variable {η ρ Δ H₀ : ℝ}
local notation "𝑳" => (Mica.leading η/z.w)
local notation "𝒀" => ((1+z.ε)^3*(Mica.price a z.w η*z.w))

local notation "𝔘" => Sill.give r i (groups 𝑪) V
local notation "𝔕" => Sap.rest r i i₀ 𝑪 𝖇 χ V V'
local notation "𝔙" => (V + Conduit.modulate χ Conduit.center V')
local notation "𝔗" => Sap.total r i i₀ 𝑪 𝖇 χ V V'
local notation "𝔇" => (3*(z.p+16*z.s)+2*((8:ℕ):ℝ)*z.u)

variable {M₀ R₀ A₀ ε₀ : ℝ}
local notation "𝔾" => Aegis.main I r 𝒮
local notation "𝑰" => Stem.input r 𝔘 ψ
local notation "𝑱" => Flux.incoming r 𝔙 ψ
variable {φ : Momentum → ℝ} {C₁ r₁ : ℝ}
    {T₁ : Skein.Input L (Bool × Axial.Label L) (Wave (Space I (Site L)))}
local notation "𝓑" => (Tansy.major z C₁)
local notation "𝓖" => (Azalea.small a r z.d (Tansy.minor z C₁) T₁)

variable {W₁₀ W₁₁ : Type} [Fintype W₁₀] [Fintype W₁₁] {b₁₁ M₁₁ : ℝ}
    {J₀ : Skein.Symbol L W₁₀} {T₀ : Skein.Input L W₁₀ (Wave (Space I (Site L)))}
    {G₁ : Verbena.Symbol L W₁₁} {Q₁ : Verbena.Input L W₁₁ (Wave (Space I (Site L)))}
    {P₁ : Site L → Site L → Site L → Wave (Space I (Site L))} {i₁₁ : I}
local notation "𝓝₁" => (Ginkgo.transport r i₁₁ (Rowan.low 𝒮) P₁)
local notation "𝔗₁₁" => (Hemp.send r i₁₁ 𝒮 P₁)
local notation "𝑨₁₁" => (Ginkgo.send (fun _ _ => 1) P₁)

local notation "𝓓" => (2*(b₁₁+(Quill.returnCost z 𝑨+𝓑)))
local notation "𝓗" => (Verbena.lossFactor a*Verbena.remainder h z.d (Quill.directCost z) 𝓓 M₁₁
  𝔾 𝑰 (Azalea.append T₀ (Azalea.append 𝑱 T₁)) Q₁)
variable {P₀ M₁ : ℝ}

variable {b₁₅ A₁₅ G₁₅ J₁₅ : ℝ} {D₁₅ : Site L → Wave (Site L)}
local notation "𝓥₁" => Bramble.bare z W Y Z (Flux.incoming r 𝔙 ψ)
local notation "𝓥₂" => Seaweed.added z W C₁ φ T₁
local notation "𝓕" => (Seaweed.price r b₁₅ A₁₅ G₁₅ (z.B*z.w) J₁₅ 𝓗 (K*M₀ + r^2*M₁ + 𝓗)
    𝓖 (Nettle.expense b₁₅ ψ D₁₅) (Truncated.cost a ψ))
local notation "𝓣₁" => (Floret.main C₁ φ T₁ r z W Y Z 𝔙 ψ)
set_option maxHeartbeats 3200000

theorem measured (hs : Mesh L z) (p : Frames z v R W Y Z)
    (htune : Mica.Tune L z η ρ Δ H₀) (hr : 1 < r) (hr' : r ≤ 2) (ha : 0 ≤ a) (hh : 0 < h) (hh' : h ≤ 1)
    (hk : 0 ≤ K) (h₁ : r*((1+a*(z.B*z.w)^2)*𝑳) ≤ K)
    (h₂ : r^2*P₀ ≤ K*g₀)
    (hd₁ : Offset.Tame C₁ φ)
    (hθ₁ : z.θ ≤ 1/16) (hσ₁ : z.σ ≤ z.θ^2) (hb₂ : z.σ < z.w/(32*C₁)) (hw₁ : 8*(C₁*z.w) ≤ 1/2)
    (hc₁₁ : Rowan.Clear 𝒮 P₁) (hs₁₁ : ∀ k u p, P₁ k u p ≠ 0 → z.σ^2 ≤ Chords.height u^2)
    (hg₁₁ : Skein.Off 𝒮 𝓝₁)
    (hJ₁₁ : Skein.Wide z.d b₁₁ 8 J₀) (hG₁₁ : Verbena.Wide z.d M₁₁ 12 G₁)
    (hT₁₁ : Skein.build J₀ T₀ = Skein.bulk (PairLog.coefficient z.σ 𝔗₁₁))
    (hg₂₂ : Verbena.build G₁ Q₁ = Verbena.bulk (Ginkgo.coeff z.σ 𝑨₁₁))
    (hprice : PairLog.weighted a z.σ (𝔗₁₁+𝓣₁) + r*Ginkgo.weightedSum a z.σ 𝑨₁₁ ≤
      P₀*Relay.energy r 𝔙 ψ + M₁)
    (hb₁₅ : 0 < b₁₅) (h₁₅ : fit r z.σ 𝒮 D₁₅ 𝓥₁ A₁₅ G₁₅)
    (h₂₅ : excess r z.σ (𝔗₁₁+𝓥₂) 𝑨₁₁ ≤ J₁₅)
    (hψ : Fits .hard ψ) (hu : ∀ x, Ray.aligned (fun o => 𝔘 o x (record I r ψ)))
    (hM : Ray.quota r 𝔘 ψ + g₀*Relay.energy r 𝔙 ψ ≤ M₀) (j : I) :
    |Sieve.near 𝝌 r 𝜇 𝒈 𝑭 𝑯 𝔘 ψ +
      Orbit.test r 𝕎 (Relay.privateList r j 𝔽 𝔙) 𝔪 ψ| ≤ 𝓕 := by
  have hf := remote_support hs p.band
  have hA : 0 ≤ 𝑨 := by linarith only [hs.eps]
  refine (Seaweed.mesh hs p.receiver (Furrow.ready hs) hf hA (paired_ends hs p)
    (data hs p) hr hr' ha hh hh' j hu htune.low p.axial hd₁ hθ₁ hσ₁ hb₂ hw₁
    hc₁₁ hs₁₁ hg₁₁ hJ₁₁ hG₁₁ hT₁₁ hg₂₂ hψ hprice hb₁₅ h₁₅ h₂₅).trans ?_
  refine raise_price hb₁₅ le_rfl (add_le_add ?_ le_rfl)
  have hv := volume_pos L
  have hq : 0 ≤ Ray.quota r 𝔘 ψ := sum_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ Relay.energy r 𝔙 ψ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h₀₀ : r*((1+a*(z.B*z.w)^2)/𝑉*(𝑳*𝑉)) ≤ K := by
    rw [show (1+a*(z.B*z.w)^2)/𝑉*(𝑳*𝑉) = (1+a*(z.B*z.w)^2)*𝑳 by field_simp]
    exact h₁
  linarith only [mul_le_mul_of_nonneg_right h₀₀ hq,
    mul_le_mul_of_nonneg_right h₂ hV,mul_le_mul_of_nonneg_left hM hk]

end Seaweed
end Moat
