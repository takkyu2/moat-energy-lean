module

public import Moat.SeaweedMeasured
public import Moat.ElmRemote

/-! # Remote return with a localized annihilation defect
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Seaweed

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
    h' z.u τ (z.B*z.w/4) (3*z.σ) (Moat.kinetic ψ)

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

theorem remote (hs : Mesh L z) (p : Frames z v R W Y Z)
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
    (hu : ∀ x, Ray.aligned (fun o => 𝔘 o x (record I r ψ)))
    (hM : Ray.quota r 𝔘 ψ + g₀*Relay.energy r 𝔙 ψ ≤ M₀)
    (ht : t₀ ≤ z.h₀) (hw : ∀ k, gap k 0 ≤ 2*D → χ k = 1) (hD : 2*𝔇+28*v ≤ D)
    (hp₀ : 𝒯) (hτ : τ ≤ z.σ) (hb : 12 ≤ z.B)
    (hκ : 1 ≤ κ) (htR : z.t ≤ R) (hR : R ≤ κ^2*z.t) (ht' : z.t ≤ 1/100)
    (hE : 0 ≤ E) (hn : Patchwork.bound N ψ h' E) (hψ : State .hard N ψ)
    (hi₁ : ∀ o y, idle r (𝔕 o y))
    (he₁ : ∀ o y v, ‖𝔕 o y v‖ ≤ ε₀*‖v‖)
    (hG : 0 < G) (hi₂ : ∀ y k, idle r (𝔙 y k))
    (hQ : ∀ y v, ∑ k, ‖Relay.privateList r j 𝔽 𝔙 y k v‖^2 ≤ G*‖v‖^2) :
    |Sill.target 𝝌 r 𝑭 𝔗 ψ| ≤
      𝓕 + √(Furrow.direct L N z r (ε₀^2) 𝑳 * Moat.kinetic ψ) + √G*𝓚 := by
  refine Sap.settle (Sap.read (V:=V) (V':=V') (ψ:=ψ) (j:=j) (i:=i) (i₀:=i₀) hs p ht hr hw hD)
    (Seaweed.measured hs p htune hr hr' ha hh hh' hk h₁ h₂ hd₁ hθ₁ hσ₁ hb₂ hw₁ hc₁₁ hs₁₁ hg₁₁ hJ₁₁ hG₁₁ hT₁₁ hg₂₂ hprice hb₁₅ h₁₅ h₂₅ hψ.fits hu hM j) ?_ ?_
  · have h₀ : 0 ≤ 𝑳 := by
      have hη := htune.positive
      have hw := hs.width
      have := Contour.phaseI_pos
      unfold Mica.leading
      positivity
    exact direct_cost hs p.receiver hr hψ hi₁ (sq_nonneg ε₀) (fun o y v =>
      (pow_le_pow_left₀ (norm_nonneg _) (he₁ o y v) 2).trans_eq (mul_pow _ _ _))
      h₀ le_rfl htune.low
  exact Furrow.replace hs p hp₀ hτ hb hκ htR hR ht' hE hn hψ hr hG j hi₂ hQ

end Seaweed
end Moat
