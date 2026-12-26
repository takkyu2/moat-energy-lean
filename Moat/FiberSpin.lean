module

public import Moat.FiberSum

/-! # Both orientations and admissible mesh sizes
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

omit [NeZero L] in
theorem far_turn (h : Far α B w k) (b : Bool) : Far α B w (turn b k) := by
  refine ⟨fun o => ?_,by rw [turn_height];exact h.2⟩
  cases b
  · exact h.1 o
  cases o
  · exact h.1 true
  · exact h.1 false

omit [NeZero L] in
theorem g_turn (b : Bool) (k : Site L) : g (momentum (turn b k)) = g (momentum k) := by
  cases b
  · rfl
  exact Side.turn_g k

omit [NeZero L] in
theorem turn_twice (b : Bool) (k : Site L) : turn b (turn b k) = k := by
  cases b <;> rfl

def Fits (o b : Bool) (α B w ρ : ℝ) (F : Site L → ℝ) :=
  ∀ k, Fit o α B w ρ (turn b k) (F k)

theorem oriented {b : Bool} (h : Mesh L α B w ρ) (hs : Stable o α B η ρ) (hη : 0 < η)
    (hv : Fits o b α B w ρ F) :
    ∑ k, F k ≤ ((1/2+η)*phaseI)*w*Moat.volume L := by
  let E : Site L ≃ Site L := ⟨turn b,turn b,turn_twice b,turn_twice b⟩
  rw [←Equiv.sum_comp E F]
  apply total h hs hη
  intro k
  change Fit o α B w ρ k (F (turn b k))
  simpa only [turn_twice] using hv (turn b k)

theorem mesh (hα : 0 < α) (hb : 0 < B) (hρ : 0 < ρ) (hw : 0 < w) (hw' : w ≤ 1)
    (ha : 8*(B+2)*w ≤ α^2) (hr : 2*(B+2)*w ≤ ρ*α)
    (hl : step L ≤ w) (hm : 4*step L ≤ ρ*w) :
    Mesh L α B w ρ := by
  exact ⟨hα,hw,hb,by linarith only [ha,hl],by linarith only [hr,hl],hm,
    by linarith only [hm,mul_le_of_le_one_right hρ.le hw',step_pos L]⟩

theorem both (hα : 0 < α) (B : ℝ) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ o, Stable o α B η ρ := by
  obtain ⟨u,hu,hu'⟩ := stable false hα B hη
  obtain ⟨v,hv,hv'⟩ := stable true hα B hη
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro o a b x y p q z ha ha' hb hx hy hp hq hz
  cases o
  · exact hu' ha ha' hb (hx.trans (min_le_left ..))
      (hy.trans (min_le_left ..)) (hp.trans (min_le_left ..))
      (hq.trans (min_le_left ..)) (hz.trans (min_le_left ..))
  · exact hv' ha ha' hb (hx.trans (min_le_right ..))
      (hy.trans (min_le_right ..)) (hp.trans (min_le_right ..))
      (hq.trans (min_le_right ..)) (hz.trans (min_le_right ..))

end Fiber
end Moat
