module

public import Moat.PollenNorm
public import Moat.PollenBend
public import Moat.PollenPair

/-! # Fourth moments and occupation of the normalized lattice input
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Pollen
open Contour Chords Fiber Ribbon Offset Tiles Bristle
open Shear hiding Arc axis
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
local notation "𝓟" => Larch.pair (L:=L) a w t
local notation "𝑳" => Plume.norm L (2*a) (1/a) w
set_option exponentiation.threshold 5000
def rigidity := 2/phaseI + bending

theorem bounds (h : Frame x L a w) (hw : 2*w ≤ x^800)
    (hb : a ≤ Tube.margin β) (ht : t^2 ≤ a^5)
    (hd : Tame C d) (hc : C ≤ 1/x) (hi : 2304*C^4*w ≤ 1)
    (hr : Plume.share L (2*a) (1/a) w true ≤ phaseI+1)
    (hn : phaseI/2 ≤ 𝑳) (hp : Larch.penalty 𝑺 w 𝓤 ≤ t^2*w^3) :
    𝕄 𝓣 ≤ allowance C * (t^2*w^3) ∧
    Duet.second 𝓣 ≤ (6*allowance C/a)*(t^2*w) ∧
    Duet.first 𝓟 ≤ (2/phaseI)*t^4/(w*a) ∧
    Duet.expense 𝑺 (Duet.push 𝓟) (Duet.lift 𝑺 𝓣) ≤ rigidity * (t^2*w^3) := by
  have hh := mass h hw hd hc hr hn hp
  refine ⟨hh,norm h hb hh,pair_norm h hn,?_⟩
  rw [rigidity,add_mul]
  exact add_le_add (pair_bend h hn ht) (bend h hd hi hn hp)

end Pollen
end Moat
