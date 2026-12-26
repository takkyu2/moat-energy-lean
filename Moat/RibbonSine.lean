module

public import Moat.RibbonScale

/-! # Separation of both sine coordinates and a uniform inverse cosine modulus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ribbon

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords Shear
open Drift hiding step
variable {u : ℝ × ℝ} {q k : Momentum} {a b r : ℝ}

theorem cos_margin (e : Arc) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    z^4/2 ≤ cos (arc e z).1 ∧ cos (arc e z).1 ≤ 1-z^4/2 := by
  have hu := (coord_inside hz).2
  rw [Tube.first_cos e hz]
  unfold coord at *
  split <;> constructor <;> linarith

theorem angle_floor (ha : 0 ≤ cos a) (hb : cos a ≤ 1-z^4/2) :
    z^2/2 ≤ |sin a| := by
  have hh : cos a ≤ 1 := cos_le_one a
  have he := sin_sq_add_cos_sq a
  have h₁ : z^4/2 ≤ sin a^2 := by nlinarith only [ha,hb,hh,he]
  have h₂ : (z^2/2)^2 ≤ |sin a|^2 := by
    rw [sq_abs]; nlinarith only [h₁,sq_nonneg (z^2)]
  exact le_of_sq_le_sq h₂ (abs_nonneg _)

theorem angles (e : Arc) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    z^2/2 ≤ |sin (arc e z).1| ∧ z^2/2 ≤ J (arc e z) := by
  obtain ⟨ha,hb⟩ := cos_margin e hz
  have he : cos (arc e z).1 + cos (arc e z).2 - 1 = 0 :=
    (arc_mem e (Set.Ioo_subset_Icc_self hz)).2.2
  have hh : 0 ≤ z^4/2 := by positivity
  exact ⟨angle_floor (hh.trans ha) hb,angle_floor (by linarith only [hh,hb,he])
    (by linarith only [ha,he])⟩

theorem signed_recover (ha : a ∈ Set.Icc (0:ℝ) π) (hb : b ∈ Set.Icc (0:ℝ) π)
    (hx : Small x) (hc : |cos a-cos b| ≤ x^798) : |a-b| ≤ x^396 := by
  have hs : (sin a-sin b)^2 ≤ |(sin a)^2 - (sin b)^2| := by
    rw [sq_sub_sq,abs_mul,←sq_abs,sq,abs_of_nonneg
        (add_nonneg (sin_nonneg_of_mem_Icc ha) (sin_nonneg_of_mem_Icc hb))]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact (abs_sub ..).trans_eq (by rw [abs_of_nonneg (sin_nonneg_of_mem_Icc ha),
        abs_of_nonneg (sin_nonneg_of_mem_Icc hb)])
  have ht : |sin a-sin b| ≤ x^397 := by
    apply le_of_sq_le_sq _ (pow_nonneg hx.pos.le _)
    rw [sq_abs,←pow_mul]
    refine hs.trans ?_
    rw [show sin a^2 - sin b^2 = cos b^2 - cos a^2 by
      linarith only [sin_sq_add_cos_sq a,sin_sq_add_cos_sq b],sq_sub_sq,abs_mul,abs_sub_comm]
    have hu : |cos b+cos a| ≤ 2 := (abs_add_le ..).trans
      (by linarith only [abs_cos_le_one b,abs_cos_le_one a])
    exact (mul_le_mul hu hc (abs_nonneg _) (by norm_num)).trans hx.drop
  have hr : |a-b| ≤ 3*π/2 := by
    rw [abs_le]; constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,pi_pos]
  have hh := Mid.recover (pow_nonneg hx.pos.le 397) zero_le_one hr
    (by simpa using hc.trans (hx.mono (i:=397))) (by simpa using ht)
  rw [one_mul] at hh
  exact hh.trans hx.drop

end Ribbon
end Moat
