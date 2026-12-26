module

public import Moat.PecanOrder
public import Moat.PecanContinuous

/-! # Endpoint parameters for an arbitrary fixed tolerance
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Pecan
open LZ
variable {φ : Momentum → ℝ} {D τ p d ε r a ν κ x η : ℝ}
set_option exponentiation.threshold 5000
set_option maxHeartbeats 3500000

theorem along (φ : Momentum → ℝ) (D τ p d a : ℝ) :
    Continuous (fun t : ℝ => side φ D τ p d t 0 0 a 0 t 0) := by
  have hc := (side_cont φ D τ p d a).comp (show Continuous
    (fun t : ℝ => (t,(0:ℝ),(0:ℝ),(0:ℝ),t,(0:ℝ))) by fun_prop)
  simp only [Function.comp_def] at hc
  exact hc

theorem choose (hφ : Profile φ) (hκ : 0 < κ) (hD : 1 ≤ D) (a : ℝ) :
    ∃ τ p d ε : ℝ, 0 < τ ∧ 0 < p ∧ p ≤ 1/2 ∧ 0 < d ∧ 0 < ε ∧ ε ≤ p^6 ∧
      ε ≤ 1/(64*D) ∧ rate D τ p 0 < κ ∧
      side φ D τ p d ε 0 0 a 0 ε 0 < limit φ+κ := by
  obtain ⟨τ,p,hτ,hp,hp',hr,hs⟩ := pick hφ hκ D a
  have hh : Continuous (fun d => side φ D τ p d 0 0 0 a 0 0 0) := by
    simp_rw [at_zero]
    fun_prop
  obtain ⟨d,hd,-,hd'⟩ := Lupin.smaller hh zero_lt_one hs
  have he := along φ D τ p d a
  obtain ⟨ε,hε,hε',hc⟩ := Lupin.smaller he (by positivity : 0 < min (p^6) (1/(64*D))) hd'
  exact ⟨τ,p,d,ε,hτ,hp,hp',hd,hε,(le_min_iff.mp hε').1,(le_min_iff.mp hε').2,hr,hc⟩

end Pecan
end Moat
