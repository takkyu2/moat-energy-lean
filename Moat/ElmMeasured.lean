module

public import Moat.ElmChannel
public import Moat.CloveAccount

/-! # Corrected return in the measured estimate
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


set_option maxHeartbeats 1300000 in
theorem measured (hs : Mesh L z) (p : Frames z v R W Y Z)
    (htune : Mica.Tune L z η ρ Δ H₀) (hr : 1 < r) (ha : 0 ≤ a) (hh : 0 < h) (hh' : h ≤ 1)
    (hk : 0 ≤ K) (h₁ : r*((1+a*(z.B*z.w)^2)*𝑳) ≤ K)
    (h₂ : r^2*P₀+Quill.extra a r h (returnCost z 𝑨+𝓑) ≤ K*g₀)
    (hd₁ : Offset.Tame C₁ φ)
    (hθ₁ : z.θ ≤ 1/16) (hσ₁ : z.σ ≤ z.θ^2) (hb₂ : z.σ < z.w/(32*C₁)) (hw₁ : 8*(C₁*z.w) ≤ 1/2)
    (hprice : channel C₁ φ T₁ a r z W Y Z 𝔙 ψ ≤ P₀*Relay.energy r 𝔙 ψ + M₁)
    (hψ : Fits .hard ψ) (hu : ∀ x, Ray.aligned (fun o => 𝔘 o x (record I r ψ)))
    (hu₁ : Skein.single z.d 𝔾 𝑰 ≤ 2*R₀)
    (hu₂ : Skein.single z.d 𝔾 𝑱 ≤ 1/g₀*R₀)
    (hu₃ : Skein.pair z.d 𝔾 𝑱 ≤ (2+2*(Mirror.fee I r/2)^2)/g₀*R₀)
    (hM : Ray.quota r 𝔘 ψ + g₀*Relay.energy r 𝔙 ψ ≤ M₀) (j : I) :
    |Sieve.near 𝝌 r 𝜇 𝒈 𝑭 𝑯 𝔘 ψ +
      Orbit.test r 𝕎 (Relay.privateList r j 𝔽 𝔙) 𝔪 ψ| ≤ 𝓕 := by
  have hf := remote_support hs p.band
  have hb := (Quill.direct hs p.receiver (Furrow.ready hs) hf).nonneg
  have hA : 0 ≤ 𝑨 := by linarith only [hs.eps]
  have hD := (Quill.returned hs p.receiver (Furrow.ready hs) hf hA (paired_ends hs p)
    (data hs p)).nonneg
  have hp := (Tansy.bounds hs p.axial hd₁ hθ₁ hσ₁ hb₂ hw₁).1.nonneg
  refine (Elm.mesh hs p.receiver (Furrow.ready hs) hf hA (paired_ends hs p)
    (data hs p) hr ha hh hh' j hu htune.low p.axial hd₁ hθ₁ hσ₁ hb₂ hw₁ hψ hprice).trans ?_
  refine mul_le_mul_of_nonneg_right (add_le_add (sqrt_le_sqrt
    (add_le_add (Clove.account ha hh hb (add_nonneg hD hp) hu₁ hu₂ hu₃ ?_ h₂ hk hM)
      le_rfl)) le_rfl) (sqrt_nonneg _)
  refine le_trans (le_of_eq ?_) h₁
  have hv := volume_pos L
  rw [show (1+a*(z.B*z.w)^2)/𝑉*(𝑳*𝑉) = (1+a*(z.B*z.w)^2)*𝑳 by field_simp]

end Elm
end Moat
