module

public import Moat.FourLegInvoice
public import Moat.FourLegRows

/-! # A symmetric physical quartet from two ordered amplitudes and their corrections
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace FourLeg
open Graft
variable {L : ℕ} [NeZero L] {Q P k l p q x y z u : Site L}
    {t a b c d ε : ℝ} {T U : Duet.Kernel L} {f : Site L → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
variable {A B F G : Array4 L ℝ} {V W : Array4 L ℂ}
variable {R : Type} [AddCommMonoid R]
theorem result (h : Duet.Axis Q) (he : 0 < ε) (ha : ordered A) (hb : ordered B)
    (t : ℝ) (F G : Array4 L ℝ) (T : Duet.Kernel L) :
    let V := trial Q t (A+F) (B+G)
    let cost := fun f => t^2/2*(quote (Q+Q) ε f A F + quote 0 ε f B G)
    Quartet.symmetric V ∧ ∀ x : Site L,
      cube (V x)/6 ≤ cost (flat L) ∧
      cube (stencil V x)/6 ≤ cost kin ∧
      cube (stencil (stencil V) x)/6 ≤ cost bend ∧
      square (V x x + (2*Duet.tone Q t x) • Duet.three Q T x) ≤
        4*t^2*(Duet.second (row (Q+Q) (A+F) - T) + Duet.second (row 0 (B+G) - T)) := by
  dsimp only
  refine ⟨symmetric ..,fun x => ?_⟩
  obtain ⟨h₀,h₁,h₂⟩ := local_cost h t (A+F) (B+G) x
  rw [h₀,h₁,h₂]
  exact ⟨estimate h flat_pos flat_neg ha hb he t F G,estimate h kin_pos kin_neg ha hb he t F G,
    estimate h bend_pos bend_neg ha hb he t F G,contact h ..⟩

end FourLeg
end Moat
