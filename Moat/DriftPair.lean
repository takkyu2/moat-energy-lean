module

public import Moat.DriftRoot
public import Moat.DriftScale

/-! # Two moving centers and their complementary legs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Drift

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
open LZ.Mid
variable {x a b r t : ℝ} {p q k : Momentum}
set_option exponentiation.threshold 5000

structure Params (x : ℝ) (p q : Momentum) : Prop extends Small x where
  mem : q ∈ curve
  lower : x ≤ J q
  move : ‖q-p‖ ≤ x^320

structure Roots (x : ℝ) (p q : Momentum) (v : Bool → Momentum) : Prop where
  size : ∀ i, ‖v i‖ ≤ x^300
  pair : ∀ i, v i + v (!i) = q-p
  zero : ∀ i, g (center q i + v i) = 0

theorem Params.base (h : Params x p q) : Params x q q :=
  ⟨h.toSmall,h.mem,h.lower,by rw [sub_self,norm_zero]; exact pow_nonneg h.pos.le _⟩

theorem Params.roots (h : Params x p q) : ∃ v, Roots x p q v := by
  have hx := h.pos
  have hp : 4 * ‖q-p‖ ≤ x^310 * J q := by
    refine (mul_le_mul_of_nonneg_left h.move (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.lower (pow_nonneg hx.le 310))
    rw [←pow_succ]
    exact h.drop
  have hr : 32*x^310 ≤ J q := (show 32*x^310 ≤ x by
    simpa using h.drop (i := 1) (j := 310) (C := 32)).trans h.lower
  obtain ⟨u,v,he,hu,hv,hu',hv'⟩ := solve h.mem (hx.trans_le h.lower) hp hr
  refine ⟨fun i => if i then v else u,?_,?_,?_⟩
  · intro i
    cases i
    · exact hu.trans (h.mono (by decide))
    · exact hv.trans (h.drop (by decide))
  · intro i
    cases i
    · exact he
    · exact (add_comm v u).trans he
  · intro i
    cases i
    · exact hu'
    · exact hv'

theorem origin (h : Small x) (hq : q ∈ curve) : Roots x q q 0 := by
  refine ⟨fun i => ?_,fun i => by simp,fun i => by simpa using center_zero hq i⟩
  simpa using pow_nonneg h.pos.le 300

variable {v : Bool → Momentum}

theorem Roots.complement (hv : Roots x p q v) (d : Bool) (k : Momentum) :
    Q-p-(k+v d) = Q-q-k+v (!d) := by
  have hh := hv.pair d
  calc
    _ = Q-q-k + ((q-p)-v d) := by abel
    _ = _ := by rw [←hh,add_sub_cancel_left]
end Drift
end Moat
