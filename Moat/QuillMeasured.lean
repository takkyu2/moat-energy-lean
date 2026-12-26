module

public import Moat.QuillRecord

/-! # All creation errors in the joint bound are charged to occupation outside the tips
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Quill

open Moat.Chords Moat.Shear Moat.Compass Moat.Vane Moat.Spectral
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]
    {Z : Finset (Site L)} {a b c h r D : ℝ} {k p q v : Site L}
local notation "𝑉" => volume L

variable {z : Size} {f : Site L → ℝ} {o : Bool}
local notation "𝒳" => Cloud.part L z.u
local notation "𝒴" => Aperture.disk L z.p
local notation "𝒲" => Aperture.disk L (z.p+16*z.s)
local notation "𝜇" => Tray.distribution (Cloud.part L z.u) 8
local notation "𝑯" => Tariff.low (2*z.α) z.B z.w
local notation "𝑸" => Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8) f
local notation "𝝌" => Vane.window (Cloud.part L z.u) 8 Z (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s))
local notation "𝝃" => Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ)
local notation "𝒮" => Spectral.edges L (16*z.δ^2) z.h₀

variable {F : Bool → J → Site L → ℝ} {m : Site L → ℝ} {A C : ℝ}
local notation "𝕊" => Sill.send (2*z.α) Z (Aperture.disk L z.p) m
local notation "𝕄" => Patchwork.couple F (Sill.send (2*z.α) Z (Aperture.disk L z.p) m)
local notation "𝕎" => Tray.run (Cloud.part L z.u)
    (Receiver.fold (Patchwork.lift (2*z.α) C (Patchwork.couple F (Sill.send (2*z.α) Z (Aperture.disk L z.p) m)))) 8
local notation "𝔽" => Receiver.byAxis J (Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8) f)
local notation "𝔪" => (fun k p : Site L => -(Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) k *
    Vane.escape (Cloud.part L z.u) 8 z.θ (2*z.σ) p))

open Moat.Mirror
variable {ψ : Wave (Site L)} {U : Bool → Mirror.Test I L} {V : Site L → Bool × J → Op I (Site L)}
    {β Y : ℝ}

open Moat.Aegis Moat.Receiver
variable [Nonempty I]
    {E H : Type} [Fintype E] [Fintype H]
    {P : Bool × J → Site L → ℝ} {e₀ : E → Site L → ℝ}
    {Q : Bool → H → Site L → ℝ} {f₀ : Site L → ℝ}
    {i j l i₀ j₀ l₀ : I} {g₀ K t d : ℝ} {h₀ : 0 < g₀} {hc : 0 < c}
    {S : Finset (Site L)}

local notation "𝔘" => Aegis.front z.d r t i i₀ j l j₀ l₀ P e₀ Q f₀
    (Spectral.edges L (16*z.δ^2) z.h₀) h₀ hc
local notation "𝔙" => Aegis.rear z.d r t i i₀ j l j₀ l₀ P e₀ Q f₀
    (Spectral.edges L (16*z.δ^2) z.h₀) h₀ hc

theorem Mesh.enough_steps (s : Mesh L z) : 1 ≤ z.d*L := by
  have he := mul_le_of_le_one_left (show 0 ≤ z.d*L from mul_nonneg s.step.le (Nat.cast_nonneg _))
    (by linarith only [s.top] : z.u ≤ 1)
  linarith only [s.smooth,he]

def residue (I : Type) [Fintype I] (z : Size) (a r h g₀ A : ℝ) :=
  tails a r h g₀ (directCost z) (returnCost z A) (Mirror.fee I r/2)

set_option maxHeartbeats 750000 in
theorem measured (s : Mesh L z) (hz : Plateau.Window z.s z.p z.ε Z)
    (hf : Tray.Soft z.d 1 8 f) (hf' : Tariff.Supported (2*z.α) z.B z.w f)
    (hA : 0 ≤ A) (hF : Patchwork.Ends (2*z.α) (z.θ/4) A F 𝕊)
    (hM : Patchwork.Data (2*z.α) (z.θ/4) A C z.t 𝕄)
    (hr : 1 < r) (ha : 0 ≤ a) (hh : 0 < h) (hh' : h ≤ 1)
    (hp : Colors i i₀ j l j₀ l₀) (hP : Receiver.disjoint P)
    (ht : Mirror.fee I r * (area f₀/𝑉) ≤ c) (hv : ‖ψ‖ = 1)
    (hβ : ∀ o, Spectral.area (𝑯 o : Site L → ℝ) ≤ β) (hY : ∀ o, radialPrice a z f o ≤ Y)
    (hk : 0 ≤ K) (h₁ : r*((1+a*(z.B*z.w)^2)/𝑉*β) ≤ K)
    (h₂ : r^2*((2/𝑉)*(((1+z.e)*A)*Y))+Quill.extra a r h (returnCost z A) ≤ K*g₀) :
    |Sieve.near 𝝌 r 𝜇 (fun k => g (momentum k)*f k) f 𝑯 𝔘 ψ +
      Orbit.test r 𝕎 (Relay.privateList r j 𝔽 𝔙) 𝔪 ψ| ≤
      √(K*accounts g₀ t z.d P e₀ Q 𝒮 ψ +
        residue I z a r h g₀ A * overlapCost z.d 𝒮 ψ) * √(Truncated.cost a ψ) := by
  have hu : ∀ x, Ray.aligned (fun o => 𝔘 o x (record I r ψ)) :=
    fun x => Receiver.aligned hr hP i _ x (record I r ψ)
  refine (Quill.joint s hz hf hf' hA hF hM hr ha hh hh' j hu hβ hY 𝔙).trans ?_
  have hb := (Quill.direct s hz hf hf').nonneg
  have hD := (Quill.returned s hz hf hf' hA hF hM).nonneg
  exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt (record_cost hr hp hP ht s.step s.enough_steps hv
    ha hh hb hD hk h₁ h₂)) (sqrt_nonneg _)

end Quill
end Moat
