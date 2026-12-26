module

public import Moat.LaurelCharge
public import Moat.SapRemote

/-! # Losses retained when returning to the physical hard-core target
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Laurel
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
local notation "𝖆" => Quill.tails a r h g₀ (Hazel.cost z) (Quill.returnCost z 𝑨) (Mirror.fee I r/2)
local notation "𝔜" => (Ray.quota r 𝔘 ψ + g₀*Relay.energy r 𝔙 ψ)
local notation "𝔏" => Hazel.loss z.w (Stem.mean 𝜇 𝑯) 𝑰
local notation "𝔓" => (r*((1+a*(z.B*z.w)^2)/𝑉*𝔏))
local notation "𝓕" => (√(K*𝔜 + 𝖆*R₀ - 𝔓) * √(Truncated.cost a ψ))

set_option maxHeartbeats 1300000 in
theorem measured (hs : Mesh L z) (p : Frames z v R W Y Z)
    (htune : Mica.Tune L z η ρ Δ H₀) (hr : 1 < r) (ha : 0 ≤ a) (hh : 0 < h) (hh' : h ≤ 1)
    (hk : 0 ≤ K) (h₁ : r*((1+a*(z.B*z.w)^2)*𝑳) ≤ K)
    (h₂ : r^2*(2*(((1+z.e)*𝑨)*𝒀))+Quill.extra a r h (returnCost z 𝑨) ≤ K*g₀)
    (hu : ∀ x, Ray.aligned (fun o => 𝔘 o x (record I r ψ)))
    (hu₁ : Skein.single z.d 𝔾 𝑰 ≤ 2*R₀)
    (hu₂ : Skein.single z.d 𝔾 𝑱 ≤ 1/g₀*R₀)
    (hu₃ : Skein.pair z.d 𝔾 𝑱 ≤ (2+2*(Mirror.fee I r/2)^2)/g₀*R₀)
    (j : I) :
    |Sieve.near 𝝌 r 𝜇 𝒈 𝑭 𝑯 𝔘 ψ +
      Orbit.test r 𝕎 (Relay.privateList r j 𝔽 𝔙) 𝔪 ψ| ≤ 𝓕 := by
  have hf := remote_support hs p.band
  have hb := (Hazel.adapt hs p.receiver (Furrow.ready hs) hf).nonneg
  have hA : 0 ≤ 𝑨 := by linarith only [hs.eps]
  have hD := (Quill.returned hs p.receiver (Furrow.ready hs) hf hA (paired_ends hs p)
    (data hs p)).nonneg
  refine (Hazel.mesh hs p.receiver (Furrow.ready hs) hf hA (paired_ends hs p)
    (data hs p) hr ha hh hh' j hu htune.low (htune.high hs ha hf) 𝔙).trans ?_
  refine mul_le_mul_of_nonneg_right (sqrt_le_sqrt
    (Laurel.account ha hh hb hD hu₁ hu₂ hu₃ ?_ ?_ hk 𝔏)) (sqrt_nonneg _)
  · refine le_trans (le_of_eq ?_) h₁
    have hv := volume_pos L
    rw [show (1+a*(z.B*z.w)^2)/𝑉*(𝑳*𝑉) = (1+a*(z.B*z.w)^2)*𝑳 by field_simp]
  refine le_trans (le_of_eq ?_) h₂
  have hv := volume_pos L
  rw [show (2/𝑉)*(((1+z.e)*𝑨)*(𝒀*𝑉)) = 2*(((1+z.e)*𝑨)*𝒀) by field_simp]

set_option maxHeartbeats 1550000 in
theorem remote (hs : Mesh L z) (p : Frames z v R W Y Z)
    (htune : Mica.Tune L z η ρ Δ H₀) (hr : 1 < r) (ha : 0 ≤ a) (hh : 0 < h) (hh' : h ≤ 1)
    (hk : 0 ≤ K) (h₁ : r*((1+a*(z.B*z.w)^2)*𝑳) ≤ K)
    (h₂ : r^2*(2*(((1+z.e)*𝑨)*𝒀))+Quill.extra a r h (returnCost z 𝑨) ≤ K*g₀)
    (hu : ∀ x, Ray.aligned (fun o => 𝔘 o x (record I r ψ)))
    (hu₁ : Skein.single z.d 𝔾 𝑰 ≤ 2*R₀)
    (hu₂ : Skein.single z.d 𝔾 𝑱 ≤ 1/g₀*R₀)
    (hu₃ : Skein.pair z.d 𝔾 𝑱 ≤ (2+2*(Mirror.fee I r/2)^2)/g₀*R₀)
    (ht : t₀ ≤ z.h₀) (hw : ∀ k, gap k 0 ≤ 2*D → χ k = 1) (hD : 2*𝔇+28*v ≤ D)
    (hp₀ : 𝒯) (hτ : τ ≤ z.σ) (hb : 12 ≤ z.B)
    (hκ : 1 ≤ κ) (htR : z.t ≤ R) (hR : R ≤ κ^2*z.t) (ht' : z.t ≤ 1/100)
    (hE : 0 ≤ E) (hn : Patchwork.bound N ψ h' E) (hψ : State .hard N ψ)
    (hi₁ : ∀ o y, idle r (𝔕 o y))
    (he₁ : ∀ o y v, ‖𝔕 o y v‖ ≤ ε₀*‖v‖)
    (hG : 0 < G) (hi₂ : ∀ y k, idle r (𝔙 y k))
    (hQ : ∀ y v, ∑ k, ‖Relay.privateList r j 𝔽 𝔙 y k v‖^2 ≤ G*‖v‖^2) :
    |Sill.target 𝝌 r 𝑭 𝔗 ψ| ≤
      𝓕 + √(Furrow.direct L N z r (ε₀^2) 𝑳 * kinetic ψ) + √G*𝓚 := by
  refine settle (Sap.read (V:=V) (V':=V') (ψ:=ψ) (j:=j) (i:=i) (i₀:=i₀) hs p ht hr hw hD)
    (Laurel.measured hs p htune hr ha hh hh' hk h₁ h₂ hu hu₁ hu₂ hu₃ j) ?_ ?_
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

end Laurel
end Moat
