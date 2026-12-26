module

public import Moat.PollenSupport
public import Moat.PollenMass

/-! # Removal of the angular mass in the trimer norm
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
set_option exponentiation.threshold 5000
omit [NeZero L] in
theorem flat (ha : a ≤ axis p) : w^2*a ≤ Tiles.mass w p :=
  mul_le_mul_of_nonneg_left (ha.trans (J_le_cost (momentum p))) (sq_nonneg _)

theorem unweight (ht : active 𝑺 a T) :
    w^2*a*Duet.second T ≤ 6*𝕄 T := by
  have hh (q p : Site L) : w^2*a*T p q^2 ≤ 𝓜 p q*T p q^2 := by
    by_cases hz : T p q = 0
    · simp [hz]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold TripleSquare.legs
    have hp := Plume.positive w p
    have hq := Plume.positive w q
    have hk := Plume.positive w (𝑺-p-q)
    rcases ht p q hz with hs|hs|hs <;> linarith only [flat (w:=w) hs,hp,hq,hk]
  have hu := mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun q _ =>
    sum_le_sum (s:=univ) fun p _ => hh q p) (sq_nonneg 𝑽)
  simp only [←mul_sum] at hu
  unfold Duet.second TripleSquare.weight
  linarith only [hu]

theorem norm (h : Frame x L a w) (hb : a ≤ Tube.margin β)
    (hm : 𝕄 𝓣 ≤ A*(t^2*w^3)) :
    Duet.second 𝓣 ≤ (6*A/a)*(t^2*w) := by
  have hw := h.width
  have ha := h.ap
  have hu := (unweight (w:=w) (support h hb (d:=d) (t:=t) (v:=v) (Z₀:=Z₀))).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num))
  apply le_of_mul_le_mul_left _ (show 0 < w^2*a by positivity)
  exact hu.trans_eq (by field_simp)

end Pollen
end Moat
