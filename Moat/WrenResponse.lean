module

public import Moat.WrenCore
public import Moat.MicaTune
public import Moat.OffsetNumerator

/-! # A uniform modulus for the response on the moving transverse band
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

open Moat.Fiber

def target (w : ℝ) (o : Bool) (v : Site L) := Offset.value w (turn o v)

omit [NeZero L] in
theorem center (w : ℝ) (o : Bool) (v : Site L) :
    target w o v = Contour.radial (4*π*jac o v) (Tariff.band v/w) := by
  unfold target Offset.value LZ.Z Ribbon.radialIndex Duet.band
  rw [g_turn]
  rfl

omit [NeZero L] in
theorem mean {ι : Type} [Fintype ι] {μ f : ι → ℝ} (hn : ∀ k, 0 ≤ μ k)
    (hp : ∑ k, μ k = 1) (he : ∀ k, μ k ≠ 0 → |f k-a| ≤ b) :
    |(∑ k, μ k*f k)-a| ≤ b := by
  have h : (∑ k, μ k*f k)-a = ∑ k, μ k*(f k-a) := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,hp,one_mul]
  rw [h]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (b:=∑ k, μ k*b) (sum_le_sum fun k _ => ?_) (by rw [←sum_mul,hp,one_mul])
  by_cases hk : μ k = 0
  · simp [hk]
  rw [abs_mul,abs_of_nonneg (hn k)]
  exact mul_le_mul_of_nonneg_left (he k hk) (hn k)

variable (hs : Mesh L z) (ht : Mica.Tune L z η ρ Δ H₀)
include hs ht

theorem normal (hv : Outer z v) (o : Bool) :
    |Tariff.band v/z.w| ≤ H₀ ∧
    |(∑ k, 𝜇 k * (z.w*𝑯 o (v+k))) -
      resp (4*π*jac o v) (Tariff.band v/z.w)| ≤ H₀^11*ρ := by
  have hx := ht.envelope
  have hp : 0 < H₀ := by linarith only [hx]
  have hr := ht.tol_pos.le
  have ha := hs.grid.angle
  have h₁ : |jac o v|+1 ≤ H₀ := by
    rw [abs_of_pos (show 0 < jac o v by linarith only [ha,hv.1 o])]
    linarith only [hx,show jac o v ≤ 1 from s_range _]
  have h₂ : |Tariff.band v/z.w|+1 ≤ H₀ := by
    have hb : |Tariff.band v/z.w| ≤ z.B := by
      rw [abs_div,abs_of_pos hs.width,div_le_iff₀ hs.width]
      exact (outer hs hv).2
    linarith only [hb,ht.radial]
  have h₃ : 2 ≤ H₀*jac o v := ht.resolution.trans (mul_le_mul_of_nonneg_left
    (by linarith only [hv.1 o,ha]) hp.le)
  refine ⟨by linarith only [h₂],mean (Tray.nonnegative _ _) (Tray.probability hs.ready 8) ?_⟩
  intro k hk
  have hg : gap (v+k) v ≤ 2*(Δ*z.w) := by
    rw [gap_comm]
    exact Patchwork.shift_size ((Tray.width hs.small hk).trans ht.range) v
  obtain ⟨h₄,h₅,h₆⟩ := Tariff.nearby hs.width hs.tiny ht.shift.2.1 ht.shift.2.2.1
    ht.shift.2.2.2 (outer hs hv) hg o
  rw [Tariff.low,ite_eq_left h₄,mul_div_cancel₀ _ hs.width.ne']
  have he (a : ℝ) : |a-a| ≤ ρ := by rwa [sub_self,abs_zero]
  exact (Mica.response hx hr (Mica.point_shift hx hr ht.tol h₁ h₅ (he _))
    (Mica.point_shift hx hr ht.tol h₂ h₆ (he _)) (Mica.keep hx ht.tol h₃ h₅)
    (by linarith only [h₃])).2.2

theorem response (hv : Outer z v) (o : Bool) : |𝒛 o v-target z.w o v| ≤ η := by
  obtain ⟨h₁,h₂⟩ := normal hs ht hv o
  have ha := hs.grid.angle
  have hc : 0 < 4*π*jac o v := mul_pos (by positivity) (by linarith only [hv.1 o,ha])
  have he : Tariff.band v*(∑ k, 𝜇 k*𝑯 o (v+k)) =
      Tariff.band v/z.w*(∑ k, 𝜇 k*(z.w*𝑯 o (v+k))) := by
    simp only [mul_left_comm (𝜇 _) z.w,←mul_sum]
    rw [←mul_assoc,div_mul_cancel₀ _ hs.width.ne']
  rw [Sill.rest,Ray.weighted,center,←Fiber.radial_eq hc,he,sub_sub_sub_cancel_left,abs_sub_comm,
    ←mul_sub,abs_mul]
  refine (mul_le_mul h₁ h₂ (abs_nonneg _) (by linarith only [ht.envelope])).trans ?_
  rw [show H₀*(H₀^11*ρ) = H₀^12*ρ by ring]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by linarith only [ht.envelope] : 1 ≤ H₀) (by decide : 12 ≤ 45)) ht.tol_pos.le).trans ht.slack

end Wren
end Moat
