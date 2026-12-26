module

public import Moat.FurrowDirect

/-! # The remote-arc bound with no unestimated pair or supplemental signal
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

set_option maxHeartbeats 1600000 in
theorem remote_bound (hs : Mesh L z) (p : Frames z v R W Y Z)
    (hp₀ : 𝒯) (hτ : τ ≤ z.σ) (hb : 12 ≤ z.B)
    (hκ : 1 ≤ κ) (htR : z.t ≤ R) (hR : R ≤ κ^2*z.t) (ht' : z.t ≤ 1/100)
    (hE : 0 ≤ E) (hn : Patchwork.bound N ψ h' E) (hψ : State .hard N ψ)
    (hr : 1 < r) (ha : 0 ≤ a) (hh : 0 < h) (hh' : h ≤ 1)
    (hp : Aegis.Colors i i₀ j l j₀ l₀)
    (ht : Mirror.fee I r * (area f₀/𝑉) ≤ c)
    (hβ : ∀ o, Spectral.area (𝑯 o : Site L → ℝ) ≤ β₀) (hY : ∀ o, radialPrice a z 𝑭 o ≤ Y₀)
    (hk : 0 ≤ K) (h₁ : r*((1+a*(z.B*z.w)^2)/𝑉*β₀) ≤ K)
    (h₂ : r^2*((2/𝑉)*(((1+z.e)*𝑨)*Y₀))+Quill.extra a r h (returnCost z 𝑨) ≤ K*g₀)
    (ht₀ : 0 < t) (hb₀ : 0 ≤ b) (hl : 0 < log (1/z.w))
    (hY₁ : Y₀ ≤ log (1/z.w)*(b*𝑉)) (hQ : Relay.common 𝔽 (bothAxes Q))
    (hβ₀ : 0 < β) (hB : 0 ≤ B₀) (hB' : β₀ ≤ B₀*𝑉) :
    |Sill.target 𝝌 r 𝑭 (𝔘+𝔕) ψ| ≤
      √(K*accounts g₀ t z.d 𝑪 𝖊 Q 𝒮 ψ +
        residue I z a r h g₀ 𝑨 * overlapCost z.d 𝒮 ψ) * √(Truncated.cost a ψ) +
      √(direct L N z r 𝕯 B₀ * kinetic ψ) + √(listCost I r t b g₀)*𝓚 := by
  obtain ⟨hi,hu⟩ := safe (h₀:=h₀) (hc:=hc) (i:=i) (i₀:=i₀) (j:=j) (l:=l)
    (j₀:=j₀) (l₀:=l₀) (t:=t) (Q:=Q) hs p hr ht hβ₀
  have h₃ := applied (h₀:=h₀) (hc:=hc) (β:=β) hs p hp₀ hτ hb hκ htR hR ht' hE hn hψ
    hr ha hh hh' hp ht hβ hY hk h₁ h₂ ht₀ hb₀ hl hY₁ hQ
  have hv := p.axial.1
  have hσ := hs.narrow
  have he := Mirror.fee_pos I hr
  have hw := Beacon.rowCost_pos
  refine h₃.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  exact direct_cost hs p.receiver hr hψ hi (by positivity : 0 ≤ 𝕯) hu hB hB' hβ

end Furrow
end Moat
