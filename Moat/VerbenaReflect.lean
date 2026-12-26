module

public import Moat.VerbenaRender
public import Moat.GinkgoKinetic

/-! # The last two legs of the symmetrized contact test
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Verbena

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

variable {X : Type} [Fintype X] {H : Site L → X → ℂ}
    {F : Site L → Site L → Wave X} {V : Site L → Site L → Site L → Wave X}
    {T : Site L → Site L → Site L → Site L → Wave X} {r e : ℝ}


open Moat.Ginkgo (send both orbit turns inside square coeff prop)

omit [NeZero L] [InnerProductSpace ℂ E] in
theorem orbit_swap {T : Four L E} (h : ∀ k u l v, T k u l v = T k u v l)
    (k u l v : Site L) :
    orbit T k u l v = orbit T k u v l := by
  unfold orbit turns Ginkgo.inside
  conv =>
    lhs
    rw [h k u l v,h k l v u,h k v u l,h u l v k,h u v k l,h u k l v]
  abel

omit [NeZero L] in
theorem coeff_swap {T : Four L E} (h : ∀ k u l v, T k u l v = T k u v l)
    (σ : ℝ) (k u l v : Site L) :
    coeff σ T k u l v = coeff σ T k u v l := by
  rw [coeff,coeff,orbit_swap h,prop,prop,show square k u l v = square k u v l by
    unfold square;ring]

omit [NeZero L] in
theorem same (f : Site L → ℝ) (U : Site L → Site L → Site L → E)
    (k u l v : Site L) :
    send (both f) U k u l v = send (both f) U k u v l := by
  rw [send,send,add_comm l v,both,both,sub_right_comm]

end Verbena
end Moat
