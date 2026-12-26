module

public import Moat.FurrowIdentity
public import Moat.TrellisPhysical

/-! # Absence of a pair of escaping legs in the central square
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

variable (hs : Mesh L z) (p : Frames z v R W Y Z)
include hs p

theorem vanish_tip (hk : height k ≤ z.σ) (he : 𝝃 k ≠ 0) (o : Bool) (j : Label L) :
    𝑷 o j k = 0 := by
  by_contra hn
  have hr : 𝜆 k = 1 := radial_one hs.ready hs.small (by linarith only [hk,hs.shift])
  exact he (by rw [axial_live hs p hn,hr,sub_self])

theorem vanish (hk : height k ≤ z.σ) (hq : height q ≤ z.σ) (he : 𝝃 k * 𝝃 q ≠ 0) :
    couple 𝑷 𝑺 k q = 0 ∧
    Tray.run 𝒳 (lift (2*z.α) (constant z W) (couple 𝑷 𝑺)) 8 (k+q) = 0 := by
  constructor
  · funext j
    rw [couple,vanish_tip hs p hk (left_ne_zero_of_mul he),
      vanish_tip hs p hq (right_ne_zero_of_mul he),zero_mul,zero_mul,add_zero,Pi.zero_apply]
  have ht : 0 ≤ z.totalWidth := by
    unfold Size.totalWidth
    exact add_nonneg hs.low (mul_nonneg (by positivity) hs.move.le)
  have hW := (Quill.lifted (f:=𝑭) hs p.receiver (paired_ends hs p) (data hs p)).1
  have hn : 𝕎 (k+q) = 0 := by
    by_contra hm
    have hb : z.σ ≤ z.totalWidth+z.σ := le_add_of_nonneg_left ht
    obtain ⟨o,h|h⟩ := Vane.close hs.grid.angle
      (hs.margin.trans (hs.grid.narrow.trans (by linarith only [hs.grid.angle])))
      hW hm (le_add_of_nonneg_right hs.narrow.le) (hk.trans hb) (hq.trans hb)
    · exact left_ne_zero_of_mul he (covered hs.ready hs.small hs.tip
        ((add_le_add h le_rfl).trans hs.close) (by linarith only [hk,hs.shift]))
    exact right_ne_zero_of_mul he (covered hs.ready hs.small hs.tip
      ((add_le_add h le_rfl).trans hs.close) (by linarith only [hq,hs.shift]))
  rw [←Trellis.fold_run] at hn
  funext j
  exact congrFun hn ((j.1,j.2.1),j.2.2)

end Furrow
end Moat
