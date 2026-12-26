module

public import Moat.TransferChart
public import Moat.OffsetCompare

/-! # The bare exchange is the uncorrected transfer charge
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dune

open MeasureTheory Contour LZ
variable {u : ℝ × ℝ}

theorem zero_profile : Profile 0 := by
  refine ⟨contDiff_const,?_,?_⟩
  · change IsCompact (tsupport (0 : Momentum → ℝ))
    simp [tsupport]
  simp [tsupport]

def bare (D q : Momentum) (t : ℝ) :=
  2*Z q t*Z q (moved D q t)/a₀ D q t

theorem bare_eq (e : Arc) (D : Momentum) (u : ℝ × ℝ) :
    Transfer.rawChart 0 0 e (D,u) = Contour.density u.1 * bare D (arc e u.1) u.2 := by
  simp [Transfer.rawChart, Transfer.me4, bare]

theorem positive (hz : u.1 ∈ Set.Ioo (0:ℝ) 1) (e : Arc) (D : Momentum) :
    0 ≤ Transfer.rawChart 0 0 e (D,u) := by
  have hc := cost_inside e u.1 hz
  rw [bare_eq]
  apply mul_nonneg (density_pos hz).le
  unfold bare Z
  exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (radial_pos hc _).le)
    (radial_pos hc _).le) (by unfold a₀; positivity)

theorem price_pos : 0 ≤ Transfer.charge 0 0 := by
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro e _
  apply integral_nonneg_of_ae
  filter_upwards [Transfer.interior] with U hu
  exact positive hu e U.1

end Dune
end Moat
