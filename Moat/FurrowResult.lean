module

public import Moat.FurrowMeasure
public import Moat.FurrowSignal

/-! # The measured transverse signal and the two explicit errors still to be estimated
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

set_option maxHeartbeats 1200000 in
theorem remote_signal (hs : Mesh L z) (p : Frames z v R W Y Z)
    (hr : 1 < r) (ha : 0 ≤ a) (hh : 0 < h) (hh' : h ≤ 1)
    (hp : Aegis.Colors i i₀ j l j₀ l₀)
    (ht : Mirror.fee I r * (area f₀/𝑉) ≤ c) (hv : ‖ψ‖ = 1)
    (hβ : ∀ o, Spectral.area (𝑯 o : Site L → ℝ) ≤ β₀) (hY : ∀ o, radialPrice a z 𝑭 o ≤ Y₀)
    (hk : 0 ≤ K) (h₁ : r*((1+a*(z.B*z.w)^2)/𝑉*β₀) ≤ K)
    (h₂ : r^2*((2/𝑉)*(((1+z.e)*𝑨)*Y₀))+Quill.extra a r h (returnCost z 𝑨) ≤ K*g₀) :
    |Sill.target 𝝌 r 𝑭 (𝔘+𝔕) ψ| ≤
      √(K*accounts g₀ t z.d 𝑪 𝖊 Q 𝒮 ψ +
        residue I z a r h g₀ 𝑨 * overlapCost z.d 𝒮 ψ) * √(Truncated.cost a ψ) +
      |Sieve.near 𝝌 r 𝜇 𝒈 𝑭 𝑯 𝔕 ψ| +
      |score r z.t (flat (Relay.privateList r j 𝔽 𝔙)) (pairedMask z W Y Z) ψ -
        Orbit.test r 𝕎 (Relay.privateList r j 𝔽 𝔙) 𝔪 ψ| := by
  have hs₁ := signal (i:=i) (i₀:=i₀) (j:=j) (l:=l) (j₀:=j₀) (l₀:=l₀)
    (h₀:=h₀) (hc:=hc) (f₀:=f₀) (β:=β) (Q:=Q) (t:=t) (ψ:=ψ) hs p hr
  have hs₂ := measured (h₀:=h₀) (hc:=hc) (β:=β) (t:=t) (Q:=Q)
    hs p hr ha hh hh' hp ht hv hβ hY hk h₁ h₂
  exact (show ∀ x y w u b k : ℝ, x+y=w-u → |x+b| ≤ k → |w| ≤ k+|u|+|y-b| from by
    intro x y w u b k he hk
    rw [show w = x+b+u+(y-b) by linarith only [he]]
    exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
      (add_le_add hk le_rfl)) le_rfl)) _ _ _ _ _ _ hs₁ hs₂

end Furrow
end Moat
