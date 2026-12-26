module

public import Moat.FurrowResult
public import Moat.TrellisReplace

/-! # The two cutoffs on the live supports of the axial and distant legs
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
include hs

theorem escape_live (hk : 𝝃 k ≠ 1) : height k ≤ 3*z.σ := by
  have hn : sleeve 𝒳 8 z.θ (2*z.σ) k ≠ 0 := fun he => hk (by rw [escape,he,sub_zero])
  linarith only [(tip_live hs.small hs.tip hn).1,hs.shift]

theorem angle_margin : z.θ/4+2*(8:ℕ)*z.u ≤ z.θ := by
  have ht : 0 < z.totalWidth+z.σ := by
    have := hs.low
    have := hs.move
    have := hs.narrow
    unfold Size.totalWidth
    positivity
  linarith only [hs.close, mul_nonneg (zero_le_one.trans (Fringe.factor_min (2*z.α))) ht.le]

include p
theorem axial_live {j : Label L} (hk : 𝑷 o j k ≠ 0) : 𝝃 k = 1-𝜆 k := by
  have he := ((paired_ends hs p).tip o j k hk).2.1
  exact congrArg (fun x => 1-x) (tip_eq hs.small hs.tip
    ((add_le_add he le_rfl).trans (angle_margin hs)) (2*z.σ))

theorem remote_live {j : Site L} (hk : 𝑺 o j k ≠ 0) : 𝝃 k = 1 := by
  rw [escape]
  suffices sleeve 𝒳 8 z.θ (2*z.σ) k = 0 by rw [this,sub_zero]
  by_contra hn
  obtain ⟨v,hv⟩ := (tip_live hs.small hs.tip hn).2
  have hh : z.θ ≤ z.α/10^9 := by
    have he := hs.margin
    rw [Size.gapLimit] at he
    linarith only [he,mul_le_mul_of_nonneg_right hs.unit hs.grid.angle.le]
  have ht := (Furrow.outside hs p hk v).trans hv
  have ha := angle_margin hs
  norm_num at ht ha hh
  linarith only [ht,ha,hh,hs.grid.angle]

theorem apply_one (hb : 12 ≤ z.B) (o : Bool) (i : Label L) (j k q : Site L) :
    (𝜆 k * 𝑷 o i k) * (𝜑 q * 𝑺 o j q) =
      Trellis.joint 𝜑 𝝃 k q * (𝑷 o i k * 𝑺 o j q) := by
  by_cases hk : 𝑷 o i k = 0
  · simp [hk]
  by_cases hq : 𝑺 o j q = 0
  · simp [hq]
  rw [Trellis.joint,axial_live hs p hk,remote_live hs p hq]
  by_cases h : 𝜆 k = 0
  · simp [h]
  have he := radial_live hs h
  rw [bulk hs p.band (by
    have ht := mul_le_mul_of_nonneg_right hb hs.width.le
    linarith only [he,ht,hs.inner] : height k ≤ z.B*z.w/4)]
  ring

theorem identity (hb : 12 ≤ z.B) (k q : Site L) (j : Bool × Label L × Site L) :
    pairedMask z W Y Z k q j = Trellis.joint 𝜑 𝝃 k q * couple 𝑷 𝑺 k q j := by
  rcases j with ⟨o,i,j⟩
  simp only [pairedMask,couple,applyRadial,mul_add,apply_one hs p hb]
  rw [show Trellis.joint 𝜑 𝝃 q k = Trellis.joint 𝜑 𝝃 k q by unfold Trellis.joint; ring]

end Furrow
end Moat
