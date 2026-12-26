module

public import Moat.QuartetMotion

/-! # Momentum representation with a general four-particle correction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Quartet
open Moat.Graft Moat.Bath
variable {X : Type} [Fintype X] {V : Pair X} {T : Triple X}
    {B R : ℕ} [NeZero B] {x y : Site B} {t n a b d g h v : ℝ}


open Moat.Duet
variable {Q : Site B} {f : Site B → ℝ} {S : Kernel B} {A : Four (Site B)}
local notation "𝑻" => (three Q S)
local notation "𝑽" => (two f)
local notation "𝑭" => (seed 𝑽 𝑻 A)
local notation "𝒛" => (tone Q t)

theorem level_eq (h : Axis Q) (hf : ∀ p, f (-p) = f p) (hu : Full Q S) (ha : symmetric A) (x : Site B) :
    ‖ann x 𝑭‖^2 = level f S + cube (A x)/6 := by
  rw [leg_sq (two_sym hf) (three_sym hu) ha,←one_leg (two_sym hf) (three_sym hu)]
  exact congrArg (· + cube (A x)/6) (sparse_ann h hf hu x)

theorem price_eq (h : Axis Q) (hf : ∀ p, f (-p) = f p) (hu : Full Q S) (ha : symmetric A) (x : Site B) :
    ‖ga x 𝑭‖^2 = expense Q f S + cube (stencil A x)/6 := by
  rw [motion (two_sym hf) (three_sym hu) ha,←one_stencil (two_sym hf) (three_sym hu)]
  exact congrArg (· + cube (stencil A x)/6) (sparse_ga h hf hu x)

theorem bend_eq (h : Axis Q) (hf : ∀ p, f (-p) = f p) (hu : Full Q S) (ha : symmetric A) (x : Site B) :
    ‖ga2 x 𝑭‖^2 = expense Q (push f) (lift Q S) + cube (stencil (stencil A) x)/6 := by
  rw [second (two_sym hf) (three_sym hu) ha,←Graft.two_stencil (two_sym hf) (three_sym hu)]
  exact congrArg (· + cube (stencil (stencil A) x)/6) (sparse_ga2 h hf hu x)

theorem defect_eq (h : Axis Q) (hf : ∀ p, f (-p) = f p) (hu : Full Q S) (ha : symmetric A) (hm : ∑ p, f p = t^2) (ht : 0 ≤ t) (x : Site B) :
    ‖source 𝑭 (𝒛 x) x‖^2 = first (Duet.residual t f S) +
      square (A x x + (2*𝒛 x) • 𝑻 x)/2 + 2*t^2*cube (A x)/3 := by
  have he : 𝑽 x x = -𝒛 x ^ 2 := by rw [two_diag hm,tone_sq h]
  rw [contact_sq (two_sym hf) (three_sym hu) ha _ _ he,trace_norm h hf,tone_norm h ht]

end Quartet
end Moat
