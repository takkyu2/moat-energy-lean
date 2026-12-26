module

public import Moat.FurrowRemote
public import Moat.MicaTune

/-! # The transverse signal with the phase integral and an additive price
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Furrow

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
local notation "𝑪" => Axial.clip W (z.θ/32) z.h₀
local notation "𝖊" => shield W z β
local notation "𝔘" => Aegis.front z.d r t i i₀ j l j₀ l₀ (Axial.clip W (z.θ/32) z.h₀)
    (shield W z β) Q f₀ (Spectral.edges L (16*z.δ^2) z.h₀) h₀ hc
local notation "𝔙" => Aegis.rear z.d r t i i₀ j l j₀ l₀ (Axial.clip W (z.θ/32) z.h₀)
    (shield W z β) Q f₀ (Spectral.edges L (16*z.δ^2) z.h₀) h₀ hc
local notation "𝔕" => Sill.give r i₀ (probe W z)
    (Aegis.rear z.d r t i i₀ j l j₀ l₀ (Axial.clip W (z.θ/32) z.h₀)
    (shield W z β) Q f₀ (Spectral.edges L (16*z.δ^2) z.h₀) h₀ hc)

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

set_option maxHeartbeats 1800000 in
theorem uniform (hs : Mesh L z) (p : Frames z v R W Y Z)
    (htune : Mica.Tune L z η ρ Δ H₀)
    (hp₀ : 𝒯) (hτ : τ ≤ z.σ) (hb : 12 ≤ z.B)
    (hκ : 1 ≤ κ) (htR : z.t ≤ R) (hR : R ≤ κ^2*z.t) (ht' : z.t ≤ 1/100)
    (hE : 0 ≤ E) (hn : Patchwork.bound N ψ h' E) (hψ : State .hard N ψ)
    (hr : 1 < r) (ha : 0 ≤ a) (hh : 0 < h) (hh' : h ≤ 1)
    (hp : Aegis.Colors i i₀ j l j₀ l₀)
    (ht : Mirror.fee I r * (area f₀/𝑉) ≤ c)
    (hk : 0 ≤ K) (h₁ : r*((1+a*(z.B*z.w)^2)*𝑳) ≤ K)
    (h₂ : r^2*(2*(((1+z.e)*𝑨)*𝒀))+Quill.extra a r h (returnCost z 𝑨) ≤ K*g₀)
    (ht₀ : 0 < t) (hb₀ : 0 ≤ b) (hl : 0 < log (1/z.w))
    (hY₁ : 𝒀 ≤ log (1/z.w)*b) (hQ : Relay.common 𝔽 (bothAxes Q))
    (hβ₀ : 0 < β) :
    |Sill.target 𝝌 r 𝑭 (𝔘+𝔕) ψ| ≤
      √(K*accounts g₀ t z.d 𝑪 𝖊 Q 𝒮 ψ +
        residue I z a r h g₀ 𝑨 * overlapCost z.d 𝒮 ψ) * √(Truncated.cost a ψ) +
      √(direct L N z r 𝕯 𝑳 * kinetic ψ) + √(listCost I r t b g₀)*𝓚 := by
  have hv := volume_pos L
  have hη := htune.positive
  have hw := hs.width
  have hi := Contour.phaseI_pos
  refine remote_bound (h₀:=h₀) (hc:=hc) (β:=β) (B₀:=𝑳) (t:=t) hs p hp₀ hτ hb hκ
    htR hR ht' hE hn hψ hr ha hh hh' hp ht (htune.low)
    (htune.high hs ha (remote_support hs p.band)) hk ?_ ?_ ht₀ hb₀ hl ?_ hQ hβ₀
    (by unfold Mica.leading; positivity) le_rfl
  · refine le_trans (le_of_eq ?_) h₁
    rw [show (1+a*(z.B*z.w)^2)/𝑉*(𝑳*𝑉) = (1+a*(z.B*z.w)^2)*𝑳 by field_simp]
  · refine le_trans (le_of_eq ?_) h₂
    rw [show (2/𝑉)*(((1+z.e)*𝑨)*(𝒀*𝑉)) = 2*(((1+z.e)*𝑨)*𝒀) by field_simp]
  exact (mul_le_mul_of_nonneg_right hY₁ hv.le).trans_eq (mul_assoc ..)

end Furrow
end Moat
