module

public import Moat.PollenCollect
public import Moat.PollenTube
public import Moat.PollenEnd
public import Moat.PollenModify

/-! # Bounded trimer mass at the constant-term scale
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
def bill (C : ℝ) := 3*(80*(phaseI+1)+(512000*2304)*C^6)
def allowance (C : ℝ) := 2*((2/phaseI)^2*bill C+1)

theorem mass_kernel (h : Frame x L a w) (hw : 2*w ≤ x^800)
    (hd : Tame C d) (hc : C ≤ 1/x)
    (hr : Plume.share L (2*a) (1/a) w true ≤ phaseI+1) :
    𝕄 𝑲 ≤ bill C*w^3 := by
  have hh : Duet.Full 𝑺 (fun p q => 𝓜 p q/𝓖 p q^2) := by
    have hg := TripleSquare.full 𝑺 𝑫
    have hm := TripleSquare.full 𝑺 (Tiles.mass w)
    exact ⟨fun p q => by dsimp only;rw [hm.1 p q,hg.1 p q],
           fun p q => by dsimp only;rw [hm.2 p q,hg.2 p q]⟩
  refine weighted (A:=80*(phaseI+1)) hh
    (fun p q => div_nonneg (mass_bound w p q).1 (sq_nonneg _))
    (fun _ _ => le_rfl) ((tube h hw).trans ?_) (edge h hd hc)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (by norm_num)) h.width.le) (sq_nonneg _)

theorem mass (h : Frame x L a w) (hw : 2*w ≤ x^800)
    (hd : Tame C d) (hc : C ≤ 1/x)
    (hr : Plume.share L (2*a) (1/a) w true ≤ phaseI+1)
    (hn : phaseI/2 ≤ Plume.norm L (2*a) (1/a) w)
    (hp : Larch.penalty 𝑺 w 𝓤 ≤ t^2*w^3) :
    𝕄 𝓣 ≤ allowance C * (t^2*w^3) := by
  refine modify h.width hn hp (fun p => Plume.positive ..) zero_le_one ?_
    (mass_kernel h hw hd hc hr)
  intro p
  rw [one_mul]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

end Pollen
end Moat
