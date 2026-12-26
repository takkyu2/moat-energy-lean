module

public import Moat.FiberSpin

/-! # Finite low radial coefficients for either orientation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tariff
open MeasureTheory Moat.Contour Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k q : Site L} {e : Arc}
    {α δ ε η A B C d ρ w a b c r t x y z u v : ℝ}
open Moat.Chords Moat.Shear Moat.Spectral Moat.Fiber Moat.Sill
variable {m f μ : Site L → ℝ} {o : Bool} {Z Y W : Finset (Site L)}
    {s D R : ℝ}

def band (k : Site L) := g (momentum k)

def low (α B w : ℝ) (o : Bool) (k : Site L) : ℝ :=
  if Far (α/2) (B+1) w k then resp (4*π*jac o k) (band k/w)/w else 0

omit [NeZero L] in
theorem low_fit (hw : 0 < w) (hρ : 0 ≤ ρ) (α B : ℝ) (o : Bool) :
    Fiber.Fits false o (α/2) (B+1) w ρ (fun k : Site L => w^2*(low α B w o k)^2) := by
  intro k
  refine ⟨by positivity,fun hk => ?_⟩
  have hf : Far (α/2) (B+1) w k := by_contra fun hn => hk (by simp [low,hn])
  refine ⟨far_turn hf o,jac o k,band k/w,?_,?_,?_⟩
  · rw [show jac false (turn o k) = jac o k by rfl,sub_self,abs_zero];exact hρ
  · rw [band,g_turn,sub_self,abs_zero];exact hρ
  · simp only [low,ite_eq_left hf,amount,Bool.false_eq_true,↓reduceIte,
      show jac false (turn o k) = jac o k by rfl,g_turn]
    rw [band,div_pow,mul_div_cancel₀ _ (by positivity : w^2 ≠ 0)]

omit [NeZero L] in
theorem low_bound (hα : 0 < α) (hα' : α ≤ 1) (hw : 0 < w) (o : Bool) (k : Site L) :
    |low α B w o k| ≤ α⁻¹/w := by
  rw [low]
  split
  next hf =>
    have hi : α ≤ 4*π*jac o k := by
      linarith only [mul_le_mul_of_nonneg_left (hf.1 o) pi_pos.le,
        mul_le_mul_of_nonneg_right pi_gt_three.le hα.le,hα]
    have hx : 0 < 4*π*jac o k := hα.trans_le hi
    rw [abs_div,abs_of_pos hw,resp,abs_div,abs_of_pos (by positivity : 0 < (band k/w)^2+4*π*jac o k)]
    apply div_le_div_of_nonneg_right _ hw.le
    rw [←one_div,div_le_div_iff₀ (by positivity) hα]
    have he := sq_nonneg (|band k/w|-α)
    rw [sub_sq,sq_abs] at he
    linarith only [he,sq_nonneg (band k/w),hi,Screen.unit_sq hα.le hα',hα]
  rw [abs_zero]
  positivity

omit [NeZero L] in
theorem unshifted (hα : 0 < α) (o : Bool) (k : Site L) :
    |1-band k*low α B w o k| ≤ 1 := by
  rw [low]
  split
  next hf =>
    have hc : 0 < 4*π*jac o k := mul_pos (by positivity) ((half_pos hα).trans_le (hf.1 o))
    rw [show band k*(resp (4*π*jac o k) (band k/w)/w) =
        band k/w*resp (4*π*jac o k) (band k/w) by ring,
      Fiber.radial_eq hc,abs_of_pos (radial_pos hc _)]
    exact radial_le_one hc _
  norm_num

theorem low_area (h : Mesh L (α/2) (B+1) w ρ) (hs : Stable false (α/2) (B+1) η ρ)
    (hη : 0 < η) (hρ : 0 ≤ ρ) (o : Bool) :
    area (low α B w o : Site L → ℝ) ≤ (1/2+η)*phaseI*Moat.volume L/w := by
  have he := oriented h hs hη (low_fit h.width hρ α B o)
  rw [←mul_sum] at he
  have hw := h.width
  unfold area
  rw [le_div_iff₀ hw]
  apply le_of_mul_le_mul_left _ hw
  linarith only [he]

end Tariff
end Moat
