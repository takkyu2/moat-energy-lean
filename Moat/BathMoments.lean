module

public import Moat.BathInequality

/-! # Convergence of the density and the two terms of the Hamiltonian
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


variable {s : ℝ} {m t : X → ℂ}

omit [Fintype Y] in
theorem layer_two (t : X → ℂ) (a b : Wave Y) :
    Tendsto (fun n => ‖tensor a (pulse t (n+2)) + tensor b (pulse t (n+1))‖^2)
      atTop (𝓝 (‖a+b‖^2 * factor t)) := by
  simpa only [layers,map_zero,LinearMap.zero_apply,add_zero] using layer_limit t a b 0

omit [Fintype Y] in
theorem layer_one (t : X → ℂ) (a : Wave Y) :
    Tendsto (fun n => ‖tensor a (pulse t (n+2))‖^2)
      atTop (𝓝 (‖a‖^2 * factor t)) := by
  simpa only [map_zero,LinearMap.zero_apply,add_zero] using layer_two t a 0

theorem total_limit (f : X → Y → ℂ) (c : ℝ) (χ : Wave Y)
    (hm : ∀ i, (s:ℂ)*t i = m i) :
    Tendsto (fun n => total (fun i => lower (blend f c s i)) (tensor χ (pulse t (n+2))))
      atTop (𝓝 (total (shift (base f c) m) χ * factor t)) := by
  unfold total
  rw [sum_mul]
  refine tendsto_finsetSum _ fun i _ => ?_
  simp_rw [blend_pulse f c i χ hm,shift_apply]
  exact layer_two ..

theorem double_limit (f : X → Y → ℂ) (c : ℝ) (χ : Wave Y)
    (hm : ∀ i, (s:ℂ)*t i = m i) :
    Tendsto (fun n => double (fun i => lower (blend f c s i)) (tensor χ (pulse t (n+2))))
      atTop (𝓝 (double (shift (base f c) m) χ * factor t)) := by
  unfold double
  rw [sum_mul]
  refine tendsto_finsetSum _ fun i _ => ?_
  simp_rw [twice f c i χ hm,shift_apply,map_add,map_smul,smul_add,←add_assoc]
  simpa only [←add_assoc] using layer_limit t (base f c i (base f c i χ))
    (m i • base f c i χ + m i • base f c i χ) (m i • m i • χ)

omit [NeZero L] [Fintype X] [Fintype Y] in
theorem stencil_tensor (a : Site L → Wave Y) (ξ : Wave X) (x : Site L) :
    stencil (fun i => tensor (a i) ξ) x = tensor (stencil a x) ξ :=
  HC.stencil_map (tensor.flip ξ) a x

theorem motion_limit (f : Site L → Y → ℂ) (c : ℝ) (χ : Wave Y) {m t : Site L → ℂ}
    (hm : ∀ i, (s:ℂ)*t i = m i) :
    Tendsto (fun n => motion (fun i => lower (blend f c s i)) (tensor χ (pulse t (n+2))))
      atTop (𝓝 (motion (shift (base f c) m) χ * factor t)) := by
  unfold motion
  rw [sum_mul]
  refine tendsto_finsetSum _ fun x _ => ?_
  simp_rw [blend_pulse f c _ χ hm,shift_apply,HC.stencil_add,stencil_tensor]
  exact layer_two ..

omit [NeZero L] [Fintype X] [Fintype Y] in
theorem tensor_twice (a : Site L → Wave Y) (ξ : Wave X) (x : Site L) :
    stencil (stencil (fun i => tensor (a i) ξ)) x = tensor (stencil (stencil a) x) ξ :=
  map_twice (tensor.flip ξ) a x

omit [NeZero L] [Fintype Y] in
theorem add_twice (a b : Site L → Wave Y) (x : Site L) :
    stencil (stencil (fun i => a i+b i)) x = stencil (stencil a) x + stencil (stencil b) x := by
  rw [←HC.stencil_add]
  exact congrArg (fun v => stencil v x) (funext (HC.stencil_add a b))

theorem curvature_limit (f : Site L → Y → ℂ) (c : ℝ) (χ : Wave Y) {m t : Site L → ℂ}
    (hm : ∀ i, (s:ℂ)*t i = m i) :
    Tendsto (fun n => curvature (fun i => lower (blend f c s i)) (tensor χ (pulse t (n+2))))
      atTop (𝓝 (curvature (shift (base f c) m) χ * factor t)) := by
  unfold curvature
  rw [sum_mul]
  refine tendsto_finsetSum _ fun x _ => ?_
  simp_rw [blend_pulse f c _ χ hm,shift_apply,add_twice,tensor_twice]
  exact layer_two ..

end Bath
end Moat
