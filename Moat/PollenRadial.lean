module

public import Moat.LarchAttain

/-! # Mass-weighted rows from a positive difference of lattice resolvents
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Pollen
open Contour Chords Fiber Ribbon Offset Tiles Bristle
open Shear hiding Arc
open LZ
variable {L : ℕ} [NeZero L] {i j p q k l : Site L}
    {x a w s t r δ b u m A β Z₀ C v ε : ℝ} {d : Momentum → ℝ}
    {T U : Duet.Kernel L} {f g : Site L → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
local notation "𝑫" => TripleSquare.dispersion (Tiles.mass w)
local notation "𝓖" => TripleSquare.legs 𝑺 𝑫
local notation "𝓜" => TripleSquare.legs 𝑺 (Tiles.mass w)
local notation "𝓩" => Gauge.zed (2*a) (1/a) w
local notation "𝓕" => Far (2*a) (1/a) w
local notation "𝜺" => endpointAt w d
local notation "𝑲" => Barb.kernel (2*a) (1/a) w d
local notation "𝓣" => Larch.trimer (L:=L) x a w t v β Z₀ d
local notation "𝓤" => Larch.change (L:=L) x a w t v β Z₀ d
local notation "𝕄" => TripleSquare.weight 𝑺 (Tiles.mass w)
local notation "𝕲" => TripleSquare.weight 𝑺 𝑫
local notation "𝑨" => Larch.gain L a w
set_option exponentiation.threshold 5000

omit [NeZero L] in
theorem mass_bound (w : ℝ) (p q : Site L) :
    let D := TripleSquare.dispersion (Tiles.mass w (L:=L))
    0 ≤ TripleSquare.legs 𝑺 (Tiles.mass w) p q ∧
    TripleSquare.legs 𝑺 (Tiles.mass w) p q ≤ TripleSquare.legs 𝑺 D p q := by
  have hh (k : Site L) : Tiles.mass w k ≤ TripleSquare.dispersion (Tiles.mass w) k :=
    le_add_of_nonneg_left (sq_nonneg _)
  exact ⟨add_nonneg (add_nonneg (Plume.positive ..) (Plume.positive ..))
    (Plume.positive ..),add_le_add (add_le_add (hh _) (hh _)) (hh _)⟩

theorem difference {m e : ℝ} (hm : 0 ≤ m) (he : m ≤ e) :
    m/e^2 ≤ 2*(1/e-1/(e+3*m)) := by
  by_cases hz : e = 0
  · have hm' := le_antisymm (he.trans_eq hz) hm
    rw [hz,hm'];norm_num
  have hp := lt_of_le_of_ne (hm.trans he) (Ne.symm hz)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left he hm,mul_nonneg hm hp.le]

omit [NeZero L] in
theorem doubled (p q : Site L) :
    TripleSquare.legs 𝑺 (TripleSquare.dispersion (Tiles.mass (2*w))) p q =
      𝓖 p q + 3*𝓜 p q := by
  simp only [TripleSquare.legs,TripleSquare.dispersion,Tiles.mass];ring

theorem radial (w : ℝ) (q : Site L) :
    let e := TripleSquare.legs 𝑺 (TripleSquare.dispersion (Tiles.mass w))
    let g := TripleSquare.legs 𝑺 (Tiles.mass w)
    (∑ p, g p q/e p q^2) ≤ 2*𝑽 * (Gauge.row w q-Gauge.row (2*w) q) := by
  dsimp only
  have hv := volume_pos L
  refine (sum_le_sum fun p _ => difference (mass_bound w p q).1 (mass_bound w p q).2).trans_eq ?_
  simp only [Gauge.row,TripleSquare.resolvent,←mul_sum,sum_sub_distrib,doubled]
  field_simp

end Pollen
end Moat
