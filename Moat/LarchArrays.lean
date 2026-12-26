module

public import Moat.LarchEnergy
public import Moat.LarchLimit

/-! # Normalized arrays for the pair and the trimer
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Larch
open Contour Chords Fiber Ribbon Offset Tiles
open Shear hiding Arc
open LZ
variable {L : ℕ} [NeZero L] {i j p q k l : Site L}
    {x a w s t r δ b u m A β V : ℝ} {d : Momentum → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
local notation "𝑫" => TripleSquare.dispersion (Tiles.mass w)
local notation "𝓖" => TripleSquare.legs 𝑺 𝑫
local notation "𝓩" => Gauge.zed (2*a) (1/a) w
set_option exponentiation.threshold 5000

local notation "𝜺" => endpointAt w d
local notation "𝓡" => TripleSquare.resolvent 𝑺 𝑫
local notation "𝓔" => TripleSquare.exchange 𝑺 𝑫
local notation "𝓟" => Gauge.pick (2*a) (1/a) w Gauge.principal
local notation "𝓕" => Far (2*a) (1/a) w
variable {C : ℝ}
open Bristle
variable {Z : ℝ} {U T : Duet.Kernel L} {f g : Site L → ℝ}
local notation "𝑲" => Barb.kernel (2*a) (1/a) w d
local notation "𝑹" => Barb.reference (2*a) (1/a) w d
local notation "𝑷" => Plume.pair (2*a) (1/a) w 1 t
local notation "𝑭" => Plume.force (2*a) (1/a) w 1 1 d
local notation "𝒆" => Feather.row w (Feather.entry x (2*a) (1/a) w d)
local notation "𝒔" => Bristle.sheet x a w t b d
local notation "𝓗" => rest x a w t b d
local notation "𝓠" => probability x a w
local notation "𝑾" => Bristle.star (L:=L) x a w 𝓠 𝓗
local notation "𝑨" => Loom.repair (L:=L) w β Z (𝒆 + 𝒔)
local notation "𝒉" => |(t/w)^2/2-log (1/w)| ≤ 1
local notation "𝑻" => kernel x a w t b β Z d
local notation "𝑼" => repair x a w t b β Z d
local notation "𝑬" => Feather.error L x (2*a) (1/a) w d
local notation "𝑰" => indexCost b C a
local notation "𝑵" => Loom.norm (L:=L) w (𝒆+𝒔)
local notation "𝑪" => TripleSquare.weight 𝑺 (Loom.tariff w)
local notation "𝑮" => TripleSquare.weight 𝑺 𝑫
variable {v ε r₀ : ℝ}
local notation "𝑳" => Plume.norm L (2*a) (1/a) w
local notation "𝑯" => (Plume.norm L (2*a) (1/a) w)⁻¹

def gain (L : ℕ) [NeZero L] (a w : ℝ) := (Plume.norm L (2*a) (1/a) w)⁻¹
def pair (a w t : ℝ) (p : Site L) :=
  Plume.pair (2*a) (1/a) w (gain L a w) t p
def trimer (x a w t v β Z₀ : ℝ) (d : Momentum → ℝ) : Duet.Kernel L :=
  (gain L a w*t) • kernel x a w t v⁻¹ β Z₀ d
def change (x a w t v β Z₀ : ℝ) (d : Momentum → ℝ) : Duet.Kernel L :=
  (gain L a w*t) • repair x a w t v⁻¹ β Z₀ d
def value (L : ℕ) [NeZero L] (x a w t v β Z₀ : ℝ) (d : Momentum → ℝ) :=
  total (Duet.tip L) w v t (pair a w t) (trimer x a w t v β Z₀ d)
def ideal (v : ℝ) := -LZ.B / phaseI^2 - contactD / 2 * v⁻¹

theorem even (a w t : ℝ) (p : Site L) : pair a w t (-p) = pair a w t p :=
  Plume.even ..

theorem normalized (hn : 0 < 𝑳) (t : ℝ) :
    ∑ p : Site L, pair a w t p = t^2 := by
  rw [show pair (L:=L) a w t = Plume.pair (2*a) (1/a) w 𝑯 t from rfl,Plume.mass]
  field_simp

theorem trimer_sym (x a w t v β Z₀ : ℝ) (d : Momentum → ℝ) :
    Duet.Full 𝑺 (trimer x a w t v β Z₀ d) := scalar _ (symmetric ..)

theorem change_sym (x a w t v β Z₀ : ℝ) (d : Momentum → ℝ) :
    Duet.Full 𝑺 (change x a w t v β Z₀ d) := scalar _ (repair_sym ..)

theorem separate (x a w t v β Z₀ : ℝ) (d : Momentum → ℝ) :
    trimer (L:=L) x a w t v β Z₀ d =
      (gain L a w*t) • Barb.kernel (2*a) (1/a) w d - change x a w t v β Z₀ d := by
  rw [trimer,kernel,smul_sub,change]

theorem gain_pos (hn : phaseI/2 ≤ 𝑳) : 0 < gain L a w :=
  inv_pos.mpr ((half_pos phaseI_pos).trans_le hn)

theorem gain_bound (hn : phaseI/2 ≤ 𝑳) : gain L a w ≤ 2/phaseI :=
  (inv_anti₀ (half_pos phaseI_pos) hn).trans_eq (by rw [inv_div])

theorem penalty_nonneg (hw : 0 < w) (T : Duet.Kernel L) : 0 ≤ penalty 𝑺 w T :=
  add_nonneg (TripleSquare.positive 𝑺 (Loom.tariff_nonneg w) T)
    (mul_nonneg hw.le (TripleSquare.first_ge _))

end Larch
end Moat
