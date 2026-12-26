module

public import Moat.WrenResponse

/-! # Compact control of the receiving trimer coefficients
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Wren
open Moat.Chords Moat.Shear Moat.Spectral Moat.EdgeMask Moat.Axial Moat.Aperture
open Moat.Receiver Moat.Flux Moat.Lagoon
variable {L n : ℕ} [NeZero L] {H : Type} [Fintype H]
    {k v P ζ : Site L} {o : Bool}
    {r d a A B C δ θ α ε t w s p u b R : ℝ} {Z Y W X : Finset (Site L)}
    {f g m μ : Site L → ℝ} {U : Bool → Site L → ℝ}
    {F : Bool → Label L → Site L → ℝ} {G Q : Bool → H → Site L → ℝ}
local notation "𝒴" => disk L p
local notation "𝒲" => disk L (p+16*s)
local notation "𝚫" => (2*(n:ℝ)*u)

open Quill
variable {z : Size} {η ρ Δ H₀ : ℝ}
local notation "𝒳" => Cloud.part L z.u
local notation "𝒜" => Aperture.disk L z.p
local notation "𝒞" => Aperture.disk L (z.p+16*z.s)
local notation "𝑭" => Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2)
local notation "𝑮" => Vane.broad (Cloud.part L z.u) 8 (3*z.α)
local notation "𝜇" => Tray.distribution (Cloud.part L z.u) 8
local notation "𝑯" => Tariff.low (2*z.α) z.B z.w
local notation "𝑬" => EdgeMask.expand Y z.t (Vane.broad (Cloud.part L z.u) 8 (3*z.α))
local notation "𝑺" => Sill.send (2*z.α) Z (Aperture.disk L z.p)
    (EdgeMask.expand Y z.t (Vane.broad (Cloud.part L z.u) 8 (3*z.α)))
local notation "𝑷" => Axial.mask W Y (z.θ/32) z.t
local notation "𝑸" => Vane.high (Cloud.part L z.u) 8 (2*z.α) z.B z.w
    (Aperture.disk L z.p) (Aperture.disk L (z.p+16*z.s)) (Tray.distribution (Cloud.part L z.u) 8)
    (Vane.far (Cloud.part L z.u) 8 (3*z.α) (z.B*z.w/2))
local notation "𝒛" => Sill.rest 𝜇 Tariff.band 𝑯

variable (hs : Mesh L z) (ht : Mica.Tune L z η ρ Δ H₀)
include hs ht

theorem rest_bound (hv : Outer z v) (o : Bool) : |𝒛 o v| ≤ 2 := by
  have ha := hs.grid.angle
  have hc : 0 < Contour.cost (momentum (turn o v)) :=
    show 0 < 4*π*jac o v from mul_pos (by positivity) (by linarith only [hv.1 o,ha])
  have hη : η ≤ 1 := (le_mul_of_one_le_right ht.positive.le
    (one_le_pow₀ (by linarith only [hs.band] : 1 ≤ 1+(z.B+1)))).trans ht.tail
  have h₁ : |target z.w o v| ≤ 1 := Offset.response_bound hc _
  linarith only [abs_sub_abs_le_abs_sub (𝒛 o v) (target z.w o v),response hs ht hv o,hη,h₁]

variable (hf : Furrow.Frames z r R W Y Z)
include hf
theorem back (hv : Outer z v) (hc : 0 < C) (hj : ∀ o, 1 ≤ C*jac o v) (o : Bool) :
    ∑ j, 𝑸 o j v^2 ≤ 32*C := by
  have ha := hs.grid.angle
  have he := Vane.high_sq hf.receiver (by positivity : 0 < 2*z.α) hs.eps hs.back
    hs.ready hs.small hs.drift z.B z.w 𝜇 𝑭 o v
  apply he.trans
  rw [Tariff.loss,fixed hs hf hv,one_mul,←mul_div_assoc]
  have h₁ : 1 ≤ C*Sill.toll (2*z.α) o v := by
    have hh := mul_le_mul_of_nonneg_left (le_max_right (2*z.α) (jac o v)) hc.le
    unfold Sill.toll
    linarith only [hh,hj o,mul_le_mul_of_nonneg_right pi_gt_three.le
      (zero_le_one.trans ((hj o).trans hh))]
  rw [div_le_iff₀ (Sill.toll_pos (by positivity) _ _)]
  have h₂ := pow_le_pow_left₀ (by linarith only [hs.eps] : 0 ≤ 1+z.ε)
    (by linarith only [hf.receiver.small] : 1+z.ε ≤ 2) 3
  have h₃ : (𝒛 o v)^2 ≤ 2^2 := sq_le_sq.mpr (by simpa using rest_bound hs ht hv o)
  linarith only [mul_le_mul h₂ h₃ (sq_nonneg _) (by norm_num),h₁]

end Wren
end Moat
