module

public import Moat.ElmChannel
public import Moat.PecanResult

/-! # Corrected return in the frames estimate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Elm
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
local notation "𝓗" => (leftover a r h z.d (Quill.returnCost z 𝑨+𝓑) 𝒮 T₁)
local notation "𝖆" => Quill.tails a r h g₀ (Quill.directCost z) (Quill.returnCost z 𝑨+𝓑) (Mirror.fee I r/2)
variable {P₀ M₁ : ℝ}
local notation "𝓕" => ((√(K*M₀ + 𝖆*R₀ + r^2*M₁ + 𝓗)+√𝓖) * √(Truncated.cost a ψ))


variable {ξ p x : ℝ} {G₁ : Bool → Site L → Wave (Space I (Site L))}
omit [Nonempty I] in
set_option maxHeartbeats 2400000 in
theorem frames (s : Mesh L z) (hf : Frames z v R W Y Z)
    (htune : Mica.Tune L z η ρ Δ H₀) (ha : 0 ≤ a) (hp : 0 < p) (hp' : p ≤ 1) (hα : 8*z.α ≤ p^6) (hσ : z.σ ≤ p^6*z.w)
    (hB : z.B*z.w ≤ z.totalWidth) (hb : 1/p ≤ z.B)
    (hτ : 0 < τ) (hd : 0 < d) (hn : 0 < g₀) (he : 0 ≤ ε) (he' : ε ≤ p^6) (hL : 4 ∣ L)
    (hm : |(∑ o, ∑ ζ, ‖fourier (G₁ o) ζ‖^2)-g₀*𝑉| ≤ ε*(g₀*𝑉))
    (hs : Flax.Active (z.θ/64) (ε*z.w) G₁)
    (hc : ∀ v, Fiber.Far (1/(1/p^6)) (1/p^6) z.w v →
      Lagoon.bill r g₀ (Wren.weights W Y Z z) V ψ (Wren.target z.w) G₁ v ≤ ε*(g₀*𝑉))
    (hx : Ribbon.Scale x L (p^6) (1/p) z.w) (ht : z.θ/64 ≤ x^360)
    (hφ : LZ.Profile φ) (hD : Offset.Tame C₁ φ) (hDx : 4*C₁ ≤ 1/x)
    (hβ : 3*z.σ < (z.w/(32*C₁))) (hw : (8*(C₁*z.w)) ≤ z.α/4)
    (hl : 4*C₁*Sage.slide C₁ ε x ≤ 1)
    (hx' : 4*x^350 ≤ 1/8) (hu : (8*(C₁*z.w))+(2*((8:ℕ):ℝ)*z.u) ≤ 1/4)
    (hr : 2*C₁*(2*(z.w/(32*C₁))+(2*((8:ℕ):ℝ)*z.u)+ε*z.w+4*x^350*(4*(C₁*z.w))) ≤ z.w)
    (ha' : z.θ/64+(8*(C₁*z.w))+(2*((8:ℕ):ℝ)*z.u) ≤ z.α/2)
    (hi : Tansy.discrepancy g₀ 𝒳 W 8 T₁ G₁ ≤ ε*(g₀*𝑉))
    (h₀ : Pecan.rate C₁ τ p η ≤ ξ)
    (hs₁ : Pecan.side φ C₁ τ p d ε x (z.e*log (1/z.w)) a z.w ε (C₁*(z.w⁻¹*(12*(2*(2*((8:ℕ):ℝ)*z.u))))) ≤ Pecan.limit φ + ξ) :
    channel C₁ φ T₁ a r z W Y Z V ψ ≤
      Clove.price z a η ξ 𝑨 * Relay.energy r V ψ + (Pecan.limit φ + ξ)*(z.w/g₀*𝑉) := by
  have hd₀ := remote_support s hf.band
  have hA : 0 ≤ 𝑨 := by linarith only [s.eps]
  exact Pecan.result (V:=V) (ψ:=ψ) (r:=r) htune s hf.receiver hd₀ hA
    (paired_ends s hf) (data s hf) ha hp hp' hα hσ hB hb hτ hd hn he he' hL
    hm hs hc hx ht hφ hD hDx hβ hw hl hx' hu hr ha' he hi h₀ hs₁

end Elm
end Moat
