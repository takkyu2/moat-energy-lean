module

public import Moat.CanopySetup

/-! # Converting the auxiliary asymptotic upper estimate to a coarse total cap
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Canopy
open Contour Dilute Ruler
variable {x y v n β Z C M ε : ℝ} {d : Momentum → ℝ} {u : Repulsion}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
set_option exponentiation.threshold 5000
set_option maxHeartbeats 800000
variable {s : Base (B (X n)) (X n) (Y n)}
local notation "𝒚" => (Y n)
local notation "𝒘" => (W n)
local notation "𝒕" => (S n)
local notation "𝑬" => (𝒕^2*𝒘^3)
local notation "𝑳" => (P n)
local notation "𝒂" => (A n)
local notation "𝑽" => value β Z v d n
local notation "𝑱" => repair β Z v d n
local notation "𝑲" => Larch.trimer (L:=𝑳) (X n) 𝒂 𝒘 𝒕 v β Z d
local notation "𝑭" => Larch.pair (L:=𝑳) 𝒂 𝒘 𝒕
local notation "𝑵" => Plume.norm 𝑳 (2*𝒂) (1/𝒂) 𝒘
local notation "𝑶" => Plume.share 𝑳 (2*𝒂) (1/𝒂) 𝒘 true

theorem coarse {k : ℝ} (m : Bough.Room s 𝑳 (R n) β Z)
    (hi : 2/𝑰 ≤ 𝒚) (hk : k ≤ 𝒚) (he : 𝑽 ≤ 𝒕^4*𝒘/𝑰 + k*𝑬) :
    𝑽 ≤ 𝒚^6*𝑬 := by
  have hy := s.pos
  have hx := s.xpos
  have hw : 0 < 𝒘 := s.width.pos
  have ht : 0 < 𝒕 := (Bough.tone s).pos
  have hu : 𝒕/𝒘 ≤ 2*𝒚 := by
    rw [show 𝒕/𝒘 = (1+X n)*𝒚 by rw [S,W];field_simp]
    exact mul_le_mul_of_nonneg_right (by linarith only [m.small.one]) hy.le
  have hs := pow_le_pow_left₀ (div_nonneg ht.le hw.le) hu 2
  have hi' := (div_le_div_of_nonneg_right one_le_two phaseI_pos.le).trans hi
  have hg : (𝒕/𝒘)^2*(1/𝑰)+k ≤ 𝒚^6 := by
    exact (add_le_add (mul_le_mul hs hi' (by have := phaseI_pos; positivity)
      (sq_nonneg _)) hk).trans
        ((((((s.C 2).mul s.log_base).pow 2).mul s.log_base).add s.log_base).le
          (s.log_base.pow 6))
  rw [show 𝒕^4*𝒘/𝑰+k*𝑬 = ((𝒕/𝒘)^2*(1/𝑰)+k)*𝑬 by
    have := phaseI_pos
    field_simp] at he
  exact he.trans (mul_le_mul_of_nonneg_right hg (Bough.core s).pos.le)

end Canopy
end Moat
