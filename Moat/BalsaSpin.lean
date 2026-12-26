module

public import Moat.BalsaTip

/-! # Signed permutations of all three legs preserve the physical pair price
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Balsa
open Contour LZ Tiles Ribbon Chords
open Shear hiding Arc
open Drift hiding step radial
variable {L : ℕ} [NeZero L] {K P v ζ : Site L} {o i : Bool}
    {x w α B p r t a b c d : ℝ} {q k m : Momentum}
set_option exponentiation.threshold 5000

def spin (L : ℕ) (o i : Bool) : Site L ≃+ Site L where
  toFun K := if i then -(turn o K) else turn o K
  invFun K := if i then -(turn o K) else turn o K
  left_inv K := by cases i <;> cases o <;> simp [turn,Side.turn]
  right_inv K := by cases i <;> cases o <;> simp [turn,Side.turn]
  map_add' k l := by cases i <;> simp [turn_add,add_comm]

local notation "𝑺" => spin L o i

theorem spin_height (o i : Bool) (K : Site L) :
    height (spin L o i K) = height K := by
  change height (if i then -(turn o K) else turn o K) = _
  split <;> simp only [Offset.height_neg,turn_height]

theorem spin_jac (o i : Bool) (K : Site L) :
    jac false (spin L o i K) = jac o K := by
  change jac false (if i then -(turn o K) else turn o K) = _
  split
  · rw [Sill.jac_neg]; rfl
  rfl

theorem spin_band (o i : Bool) (K : Site L) :
    Duet.band (spin L o i K) = Duet.band K := by
  have he : Duet.band (turn o K) = Duet.band K := Fiber.g_turn ..
  change Duet.band (if i then -(turn o K) else turn o K) = _
  split
  · rw [←(Offset.neg_rep (actual_rep (turn o K))).band,←he,←(actual_rep (turn o K)).band]
    simp only [g,Prod.fst_neg,Prod.snd_neg,cos_neg]
  exact he

theorem spin_cut (o i : Bool) (hv : Loam.cut p w v) : Loam.cut p w (spin L o i v) := by
  refine ⟨?_,by rw [spin_height];exact hv.2⟩
  change Fiber.Far _ _ _ (if i then -(turn o v) else turn o v)
  split
  · exact Offset.far_opp (Fiber.far_turn hv.1 o)
  exact Fiber.far_turn hv.1 o

theorem spin_bare (o i : Bool) (P : Site L) (a : ℝ) :
    bare (spin L o i P) a = bare P a := by
  rw [Tiles.bare,Tiles.bare]
  congr 1
  rw [←Equiv.sum_comp (spin L o i).toEquiv
    (fun K => 1/(Duet.band K^2+Duet.band (spin L o i P-K)^2+a^2))]
  refine sum_congr rfl fun K _ => ?_
  change 1/(Duet.band (spin L o i K)^2+Duet.band (spin L o i P-spin L o i K)^2+a^2) = _
  rw [←map_sub,spin_band,spin_band]

theorem signed (o : Bool) (ζ : Site L) :
    ∃ i, 0 ≤ Chords.s (spin L o i ζ).1 := by
  rcases le_total 0 (Chords.s (turn o ζ).1) with h|h
  · exact ⟨false,h⟩
  refine ⟨true,?_⟩
  change 0 ≤ Chords.s (-(turn o ζ)).1
  rw [←(Offset.neg_rep (actual_rep (turn o ζ))).1.2,Prod.fst_neg,sin_neg,(actual_rep _).1.2]
  exact neg_nonneg.mpr h

end Balsa
end Moat
