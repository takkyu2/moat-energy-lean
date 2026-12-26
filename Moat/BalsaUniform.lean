module

public import Moat.BalsaBound
public import Moat.BalsaSpin

/-! # Absolute control of every axial diagonal on the physical compact cut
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

theorem rotate (w : ℝ) (o i : Bool) (ζ v : Site L) :
    row w (spin L o i ζ) (spin L o i v) =
      Tiles.bare (ζ-v) (Tariff.band v)-Lime.rate w (jac o v) := by
  rw [row,←map_sub,spin_bare,spin_jac]
  rw [show Tariff.band (spin L o i v) = Tariff.band v from spin_band ..]

theorem select (h : Scale x L α B w) (hz : height ζ ≤ w) (hj : jac o ζ ≤ x^360) :
    ∃ i, ‖land (spin L o i ζ)-Q‖ ≤ x^350 := by
  obtain ⟨i,hi⟩ := signed o ζ
  refine ⟨i,close h.toSmall ?_ ?_ hi⟩
  · rw [spin_height]
    exact hz.trans (h.high.trans h.mono)
  rw [spin_jac]
  exact hj

theorem uniform (h : Scale x L (p^6) (1/p) w) (hp : 0 < p) (hp' : p ≤ 1)
    (hv : Loam.cut p w v) (hz : height ζ ≤ w) (hj : jac o ζ ≤ x^360) :
    |Tiles.bare (ζ-v) (Tariff.band v)-Lime.rate w (jac o v)| ≤ bound p := by
  obtain ⟨i,hi⟩ := select h hz hj
  rw [←rotate w o i]
  exact bounded h hp hp' (spin_cut o i hv) hi

end Balsa
end Moat
