module

public import Moat.BoughRamp

/-! # Seam and bulk errors at the additive coefficient scale
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bough
open Ruler LogShell
variable {N L R : ℕ} {x y β Z M : ℝ} {s : Ruler.Base N x y}
local notation "𝒘" => (x^800/y)
local notation "𝒕" => ((1+x)*x^800)
local notation "𝒏" => (x^1600)
local notation "𝒂" => (1/y^10)
local notation "𝑯" => (𝒘*y^40)
local notation "𝝆" => (𝒘*y^70)
local notation "𝒉" => (𝒘*y^500)
local notation "𝑫" => (1/y^60)
local notation "𝑪" => (y^20)
local notation "𝜺" => (1/y^4)
local notation "𝜼" => (1/y)
local notation "𝒖" => (x^20)
local notation "𝒓" => (LogShell.ratio y)
local notation "𝑬" => (𝒕^2*𝒘^3)
local notation "𝑮" => (𝒕^4*𝒘)
set_option exponentiation.threshold 5000
set_option maxHeartbeats 800000
variable {D G H J v k : ℝ}
local notation "𝑨" => (x^1190)
local notation "𝑶" => (Duet.overhead L 𝑨)
local notation "𝑸" => (x^1999)
local notation "𝒆" => (x^2006)
local notation "𝑰" => Contour.phaseI
open Mosaic.Ramp

namespace Room
variable (m : Room s L R β Z)
include m

theorem excess {P Q : ℝ} (hd : D ≤ 𝑸)
    (hp : P ≤ D+𝒆) (hp' : 0 ≤ P) (hq : Q ≤ x^1989) (hq' : 0 ≤ Q) :
    P^2 + Mosaic.Ramp.fraction R L * Q^2 ≤ D^2 + 𝑬/y := by
  have hu := (s.C 2).mul (s.axis.pow 1999)
  have hv := s.axis.pow 2006
  have hw := s.axis.pow 1989
  have hb := (((hu.mul hv).add (hv.pow 2)).add (m.gap.mul (hw.pow 2))).le
    ((core s).div s.log_base)
  have he : P^2 ≤ D^2 + (2*𝑸*𝒆 + 𝒆^2) := by
    refine (pow_le_pow_left₀ hp' hp 2).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hd hv.pos.le]
  refine (add_le_add he (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hq' hq 2) m.gap.pos.le)).trans ?_
  rw [add_assoc (D^2)]
  exact add_le_add le_rfl hb

theorem speed (hg : G ≤ 𝑸) (hg' : 0 ≤ G) : Duet.cost R L 𝑨 G ≤ G^2+𝑬/y := by
  have ho := m.overhead.pos
  have hp := m.slope.pos
  have h₀ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg ho.le)
    (by norm_num : (0:ℝ) ≤ 4)
  have h₁ := (add_le_add h₀ le_rfl).trans
    ((((s.C 4).mul (m.overhead.mul (s.axis.pow 1999))).add m.slope).le (s.axis.pow 1989))
  exact m.excess hg (m.lift hg) (by positivity) h₁ (by positivity)

theorem loss (hd : D ≤ 𝑸) (hd' : 0 ≤ D) : Duet.loss R L 𝒕 𝑨 D ≤ D^2+𝑬/y := by
  have hr := (tone s).pos
  have hx := s.xpos
  have ho := m.overhead.pos
  have hl : 0 ≤ Duet.leakage L 𝒕 𝑨 D := by rw [Duet.leakage];positivity
  have hh := m.overhead.mul (s.axis.pow 1190)
  have ha := (s.axis.pow 1999).add (s.axis.pow 2006)
  have hb := (s.C 16).mul (hh.pow 2)
  have hc := ((s.C 10).mul (tone s)).mul hh
  have h₀ := (m.leak hd).trans (add_le_add hd le_rfl)
  have h₁ := (add_le_add (add_le_add h₀ le_rfl) le_rfl).trans
    (((ha.add hb).add hc).le (s.axis.pow 1989))
  exact m.excess hd (m.leak hd) hl h₁ (by positivity)

theorem bend (hh : 0 ≤ H) :
    Mosaic.Ramp.bend R (𝑶*𝑨) (𝑶*H) ≤ 128*H^2+𝑬/y := by
  have hx := s.xpos
  have ho := m.overhead.pos
  have hw := m.rate.pos
  have ha := ((s.C 48).mul m.rate).mul (m.overhead.mul (s.axis.pow 1190))
  have hb := ((s.C 2).mul (ha.pow 2)).le ((core s).div s.log_base)
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ 𝑶*H)
    (mul_le_mul_of_nonneg_right m.twice hh) 2
  rw [Mosaic.Ramp.bend]
  linarith only [hc,hb,sq_nonneg (4*(𝑶*H)-48*Mosaic.Ramp.rate R*(𝑶*𝑨))]

end Room

end Bough
end Moat
