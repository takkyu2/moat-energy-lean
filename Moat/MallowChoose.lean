module

public import Moat.MallowContinuous
public import Moat.MallowOrder
public import Moat.MallowWidth
public import Moat.CuminChoose

/-! # Joint price to any fixed accuracy before the thermodynamic limit
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mallow
open LZ
variable {φ : Momentum → ℝ} {β : Transfer.Point → ℝ}
    {D R a a₀ τ p d ε x h w ν μ δ₀ τ₀ y r κ η : ℝ}
set_option exponentiation.threshold 5000
set_option maxHeartbeats 3000000

theorem choose (hφ : Profile φ) (hβ : Transfer.Admissible β) (hκ : 0 < κ)
    (hD : 1 ≤ D) (R a a₀ : ℝ) :
    ∃ τ p d ε δ₀ : ℝ, 0 < τ ∧ 0 < p ∧ p ≤ 1/2 ∧ 16*R ≤ 1/p ∧
      p^6 ≤ 1/(2*D) ∧ 0 < d ∧ 0 < ε ∧ ε ≤ p^6 ∧ ε ≤ 1/(64*D) ∧
      0 < δ₀ ∧ δ₀ ≤ 1 ∧ rate D R a τ p 0 < κ ∧
      ∀ᶠ τ₀ in 𝓝[>] (0:ℝ), 37*τ₀+14*δ₀ ≤ 1/(16*D) ∧
        fee φ β D R τ p d ε 0 0 a 0 ε 0 δ₀ τ₀ a₀ 0 1 < limit φ β+κ := by
  obtain ⟨τ,p,hτ,hp,hp',hp₁,hp₂,hr,hs⟩ := pick hφ hβ hκ hD R a a₀
  have hh : Continuous (fun d => fee φ β D R τ p d 0 0 0 a 0 0 0 0 0 a₀ 0 1) := by
    simp_rw [at_zero,Pecan.at_zero]
    fun_prop
  obtain ⟨d,hd,-,hd'⟩ := Lupin.smaller hh zero_lt_one hs
  have he := along φ β D R τ p d a a₀
  obtain ⟨ε,hε,hε',hc⟩ := Lupin.smaller he (by positivity : 0 < min (p^6) (1/(64*D))) hd'
  have hm := width_cont φ β D R τ p d ε a a₀
  have h₁ := (hm.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0)).eventually (gt_mem_nhds hc)
  obtain ⟨δ₀,⟨hδ,hδ',hm'⟩,h₀⟩ :=
    ((Cumin.choose (by positivity : 0 < D) R zero_lt_one).and h₁).exists
  refine ⟨τ,p,d,ε,δ₀,hτ,hp,hp',hp₁,hp₂,hd,hε,(le_min_iff.mp hε').1,
    (le_min_iff.mp hε').2,hδ,hδ',hr,?_⟩
  have ht := signal_cont φ β D R τ p d ε δ₀ a a₀
  filter_upwards [hm',(ht.continuousWithinAt (x:=0)).eventually (gt_mem_nhds h₀)]
    with t h₁ h₂ using ⟨h₁.1,h₂⟩

end Mallow
end Moat
