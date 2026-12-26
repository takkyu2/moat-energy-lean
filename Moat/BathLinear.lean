module

public import Moat.BathTrace
public import Moat.BathAffine
public import Moat.Dimer

/-! # The canonical variational inequality on a linear family of observed modes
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


def total (a : X → Module.End ℂ (Wave Y)) (χ : Wave Y) := ∑ x, ‖a x χ‖^2
def double (a : X → Module.End ℂ (Wave Y)) (χ : Wave Y) := ∑ x, ‖a x (a x χ)‖^2
def motion (a : Site L → Module.End ℂ (Wave Y)) (χ : Wave Y) :=
  ∑ x, ‖stencil (fun i => a i χ) x‖^2

def left (Y : Type) : X → Module.End ℂ (Wave (X ⊕ Y)) := fun x => ann (.inl x)

theorem total_trace (χ : Wave (X ⊕ Y)) :
    ∑ r ∈ labels χ, mass (trace r χ) = total (left Y) χ := by
  unfold mass total left
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [←trace_ann]
  exact sum_on _ _ fun _ hr => by rw [trace_ann,trace_zero hr,map_zero]

theorem double_trace (χ : Wave (X ⊕ Y)) :
    ∑ r ∈ labels χ, pairs (trace r χ) = double (left Y) χ := by
  unfold pairs double left
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [←trace_ann]
  exact sum_on _ _ fun _ hr => by rw [trace_ann,trace_ann,trace_zero hr,map_zero,map_zero]

theorem motion_trace (χ : Wave (Site L ⊕ Y)) :
    ∑ r ∈ labels χ, kinetic (trace r χ) = motion (left Y) χ := by
  have eq (r : Occ Y) (x : Site L) :
      trace r (stencil (fun i => left Y i χ) x) = ga x (trace r χ) := by
    rw [←HC.stencil_map,ga_apply]
    simp only [left,trace_ann]
  unfold kinetic motion
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [←eq]
  exact sum_on _ _ fun _ hr => by rw [eq,trace_zero hr,map_zero]

theorem aux (χ : Wave (Site L ⊕ Y)) (hp : 0 < U) (h : Supports (.finite U hp) L n μ) :
    offset (.finite U hp) L n μ*‖χ‖^2 + μ * total (left Y) χ ≤
      motion (left Y) χ + (U/2)*double (left Y) χ + 100*total (left Y) χ/L := by
  have ht := sum_le_sum (s:=labels χ)
    (fun r _ => h.2 (trace r χ) (fits_finite U hp _))
  simp only [form,Repulsion.strength,sum_add_distrib,←sum_div,←mul_sum,
    motion_trace,double_trace,total_trace,sum_trace] at ht
  exact ht

theorem linear (χ : Wave Y) (hp : 0 < U) (h : Supports (.finite U hp) L n μ)
    {f : Site L → Y → ℂ} (hf : Lift.Ortho f) :
    offset (.finite U hp) L n μ*‖χ‖^2 + μ * total (fun i => lower (f i)) χ ≤
      motion (fun i => lower (f i)) χ + (U/2)*double (fun i => lower (f i)) χ +
      100*total (fun i => lower (f i)) χ/L := by
  have ht := aux (Lift.lift (dilate f) χ) hp h
  simp only [total,motion,double,left,observed,HC.stencil_map,Lift.isometry (ortho hf)] at ht
  exact ht

end Bath
end Moat
