module

public import Moat.FiberCell

/-! # Comparing the cell, the lattice label and the contour Jacobian
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fiber
open MeasureTheory Moat.Contour Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k q : Site L} {e : Arc}
    {α δ ε η A B C d ρ w a b c r t x y z u v : ℝ}
open Moat.Chords Moat.Shear
variable {o : Bool} {F : Site L → ℝ}

theorem sine_delta (ha : 0 < α) (hb : α ≤ b) (hu : 0 ≤ u)
    (hh : |u^2-b^2| ≤ ρ*α) : |u-b| ≤ ρ := by
  apply le_of_mul_le_mul_right _ ha
  exact (mul_le_mul_of_nonneg_left (show α ≤ |u+b| from
    le_trans (by linarith only [hu,hb]) (le_abs_self _)) (abs_nonneg _)).trans
      (by rwa [←abs_mul,mul_comm (u-b),←sq_sub_sq])

theorem contour_diff (h : Mesh L α B w ρ) (hk : Far α B w (i,j))
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (hx : (arc e z).1 ∈ cell i) :
    |J (arc e z) - jac false (i,j)| ≤ ρ := by
  apply sine_delta h.alpha (hk.1 false) (abs_nonneg _)
  let X := (arc e z).1
  let Y := (arc e z).2
  have he : |Chords.c i+Chords.c j-1| ≤ B*w := hk.2
  have h₀ : cos X + cos Y - 1 = 0 := (arc_mem e (Set.Ioo_subset_Icc_self hz)).2.2
  have h₁ : |cos X - Chords.c i| ≤ 2*step L := (cell_error hx).1
  have hu : |cos Y - Chords.c j| ≤ B*w+2*step L := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp he,abs_le.mp h₁,h₀]
  have hv : |cos Y + Chords.c j| ≤ 2 :=
    (abs_add_le ..).trans (by linarith only [abs_cos_le_one Y,c_range j])
  change |(|sin Y|)^2 - (|Chords.s j|)^2| ≤ _
  rw [sq_abs,sq_abs,show sin Y ^ 2 - Chords.s j ^ 2 =
      (cos Y + Chords.c j)*(Chords.c j-cos Y) by
        linarith only [sin_sq_add_cos_sq Y,cs j],abs_mul,abs_sub_comm (Chords.c j)]
  exact (mul_le_mul hv hu (abs_nonneg _) (by norm_num)).trans h.accurate

def Fit (o : Bool) (α B w ρ : ℝ) (k : Site L) (v : ℝ) :=
  0 ≤ v ∧ (v ≠ 0 → Far α B w k ∧
    ∃ x y, |x-jac false k| ≤ ρ ∧ |y-g (momentum k)/w| ≤ ρ ∧
      v ≤ amount o (jac false k) (g (momentum k)/w) x y)

theorem price (h : Mesh L α B w ρ) (hs : Stable o α B η ρ) (hη : 0 < η)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (hx : (arc e z).1 ∈ cell i)
    (hy : y ∈ cell j) (hf : Fit o α B w ρ (i,j) v) :
    J (arc e z) * v ≤ |sin y| * major o η (cost (arc e z)) (g ((arc e z).1,y)/w) := by
  by_cases hv : v = 0
  · rw [hv,mul_zero]
    exact mul_nonneg (abs_nonneg _) (major_pos o hη (cost_pos e (Set.Ioo_subset_Ioc_self hz)) _)
  obtain ⟨hk,u,t,hu,ht,he⟩ := hf.2 hv
  refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
    (hs (hk.1 false) (s_range _) ?_ hu ht (contour_diff h hk hz hx)
      ((cell_error hy).2.trans h.sine) ?_)
  · rw [abs_div,abs_of_pos h.width]
    exact (div_le_iff₀ h.width).mpr hk.2
  rw [←sub_div,abs_div,abs_of_pos h.width]
  exact (div_le_iff₀ h.width).mpr ((band_error hx hy).trans h.vertical)

end Fiber
end Moat
