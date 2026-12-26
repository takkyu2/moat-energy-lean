module

public import Moat.BathBlend
public import Moat.PressureCost

/-! # An auxiliary fourth kinetic moment for hard-core compression
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bath
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
    {L N M : ℕ} [NeZero L] {u : Repulsion} {n μ U : ℝ}
    {ψ φ : Wave (Site L)}


def curvature (a : Site L → Module.End ℂ (Wave Y)) (χ : Wave Y) :=
  ∑ x, ‖stencil (stencil (fun i => a i χ)) x‖^2

def Estimate (L : ℕ) [NeZero L] (A μ p q : ℝ) : Prop :=
  ∀ ψ : Wave (Site L),
    A*‖ψ‖^2 + μ * mass ψ ≤ kinetic ψ + q*curvature ann ψ + p*pairs ψ + 100*mass ψ/L

variable {A p q : ℝ}

theorem finite_estimate (hp : 0 < U) (h : Supports (.finite U hp) L n μ) :
    Estimate L (offset (.finite U hp) L n μ) μ (U/2) 0 := by
  intro ψ
  simpa only [zero_mul,add_zero,form,Repulsion.strength] using h.2 ψ (fits_finite U hp ψ)

theorem curvature_trace (χ : Wave (Site L ⊕ Y)) :
    ∑ r ∈ labels χ, curvature ann (trace r χ) = curvature (left Y) χ := by
  have eq (r : Occ Y) (x : Site L) :
      trace r (stencil (stencil (fun i => left Y i χ)) x) =
        stencil (stencil (fun i => ann i (trace r χ))) x := by
    rw [←HC.stencil_map]
    simp only [←HC.stencil_map,left,trace_ann]
  unfold curvature
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [←eq]
  exact sum_on _ _ fun _ hr => by rw [eq,trace_zero hr]; simp [stencil]

omit [NeZero L] [Fintype X] [Fintype Y] in
theorem map_twice (a : Wave X →ₗ[ℂ] Wave Y) (f : Site L → Wave X) (x : Site L) :
    stencil (stencil (fun i => a (f i))) x = a (stencil (stencil f) x) := by
  rw [←HC.stencil_map a (stencil f)]
  exact congrArg (fun v => stencil v x) (funext (HC.stencil_map a f))

theorem Estimate.linear (h : Estimate L A μ p q) (χ : Wave Y)
    {f : Site L → Y → ℂ} (hf : Lift.Ortho f) :
    A*‖χ‖^2 + μ * total (fun i => lower (f i)) χ ≤
      motion (fun i => lower (f i)) χ + q*curvature (fun i => lower (f i)) χ +
      p*double (fun i => lower (f i)) χ + 100*total (fun i => lower (f i)) χ/L := by
  have ht := sum_le_sum (s:=labels (Lift.lift (dilate f) χ))
    (fun r _ => h (trace r (Lift.lift (dilate f) χ)))
  simp only [sum_add_distrib,←sum_div,←mul_sum,curvature_trace,
    motion_trace,double_trace,total_trace,sum_trace] at ht
  simp only [total,motion,curvature,double,left,observed,map_twice,HC.stencil_map,Lift.isometry (ortho hf)] at ht
  exact ht

end Bath
end Moat
