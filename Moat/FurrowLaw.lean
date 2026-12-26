module

public import Moat.QuillCharge
public import Moat.BeaconNear
public import Moat.FurrowRadii

/-! # Area of the iterated averaging law and the normal contribution to the direct price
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

theorem distribution_le (hx : 0 < (X.card:ℝ)) (n : ℕ) (k : Site L) :
    Tray.distribution X (n+1) k ≤ 1/(X.card:ℝ) := by
  rw [Tray.distribution]
  refine div_le_div_of_nonneg_right ?_ hx.le
  have he := sum_le_sum_of_subset_of_nonneg (f:=fun y => Tray.distribution X n (k-y))
    (subset_univ X) (fun _ _ _ => Tray.nonnegative ..)
  exact he.trans_eq ((Equiv.subLeft k).sum_comp (Tray.distribution X n) |>.trans
    (Tray.probability hx n))

theorem distribution_area (hx : 0 < (X.card:ℝ)) (n : ℕ) :
    area (Tray.distribution X (n+1)) ≤ 1/(X.card:ℝ) := by
  rw [area]
  refine (sum_le_sum (g:=fun k => Tray.distribution X (n+1) k * (1/(X.card:ℝ)))
    fun k _ => ?_).trans ?_
  · rw [sq]
    exact mul_le_mul_of_nonneg_left (distribution_le hx n k) (Tray.nonnegative ..)
  rw [←sum_mul,Tray.probability hx,one_mul]

theorem area_product (hs : Mesh L z) (hb : 0 ≤ b) (hβ : β ≤ b*volume L) :
    √(area (Tray.distribution 𝒳 8))*√β ≤ 32*√b/z.u := by
  have hu := hs.move
  have hv := volume_pos L
  have hx := hs.ready
  have hm := distribution_area hx 7
  refine (mul_le_mul (sqrt_le_sqrt hm) (sqrt_le_sqrt hβ) (sqrt_nonneg _) (sqrt_nonneg _)).trans ?_
  rw [←sqrt_mul (by positivity)]
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [div_pow,mul_pow,sq_sqrt hb,one_div,inv_mul_eq_div,div_le_div_iff₀ hx (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (Cloud.part_bound (L:=L) hu hs.top).1 hb]

def normal (z : Size) (b : ℝ) := 4*((2*z.α)⁻¹/z.w)*(32*√b/z.u)

theorem normal_cost (hs : Mesh L z) (hb : 0 ≤ b) (hβ : β ≤ b*volume L)
    (he : ∀ o, area (Tariff.low (L:=L) (2*z.α) z.B z.w o) ≤ β) :
    Ray.normalPrice (Tray.distribution 𝒳 8) (Tariff.low (2*z.α) z.B z.w) ≤ normal z b := by
  have hα := hs.grid.angle
  have hw := hs.width
  refine (Ray.normal_le (Tariff.low_bound (by positivity : 0 < 2*z.α) hs.angle hw)
    (fun o => sqrt_le_sqrt (he o)) (by positivity) (Tray.distribution 𝒳 8)).trans ?_
  have hi := mul_le_mul_of_nonneg_left (area_product hs hb hβ)
    (by positivity : 0 ≤ 4*((2*z.α)⁻¹/z.w))
  norm_num [normal] at hi ⊢
  linarith only [hi]

end Furrow
end Moat
