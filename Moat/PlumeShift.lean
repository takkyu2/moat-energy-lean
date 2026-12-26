module

public import Moat.PlumeBase

/-! # Cancellation at exact pair normalization without differentiating the cutoffs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Plume

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q k : Momentum} {a b c d r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

variable {j i P : Site L} {D v : Momentum} {U : Momentum × ℝ × ℝ}
variable {W : Site L → Site L → ℝ}

variable {d : Momentum → ℝ}

variable {l k p : Site L} {C t₀ δ τ : ℝ}
local notation "𝑺" => Duet.tip L

open Offset Gauge
variable {a₀ A v : ℝ} {U : Duet.Kernel L}
local notation "𝑫" => TripleSquare.dispersion (Tiles.mass w)
local notation "𝒇" => pair α B w A t
local notation "𝒚" => force α B w A t d
local notation "𝑵" => norm L α B w
local notation "𝑯" => share L α B w
local notation "𝑿" => trace L α B w d
local notation "𝑴" => cost3 L α B w d
local notation "𝑼" => TripleSquare.dual 𝑺 𝑫 𝒚

def shifted (L : ℕ) [NeZero L] (α B w t : ℝ) (d : Momentum → ℝ) (b : ℝ) :=
  (base L α B w (norm L α B w)⁻¹ t d b - t^4*w/phaseI) / (t^2*w^3)

theorem parts (h : Scale x L α B w) :
    𝑯 false + 𝑯 true = 𝑵 := by
  rw [share,share,norm,normAvg,normAvg,normAvg,←add_div,←sum_add_distrib]
  congr 1
  refine sum_congr rfl fun P _ => ?_
  by_cases hp : Far α B w P
  · rw [pick_value hp,pick_value hp,pick_value hp]
    have hc : 0 < cost (momentum P) :=
      (h.pos.trans_le (far_jac h hp)).trans_le (J_le_cost (momentum P))
    exact sum_parts hc _
  simp [pick,trim,hp]

theorem shift_algebra (hw : 0 < w) (ht : 0 < t) (hn : 0 < a)
    (m z v b k : ℝ) :
    ((a⁻¹)^2 * (t^4*w*(m+2*(a-m))-t^2*w^3*(z+b*v/2)) - t^4*w/phaseI) /
        (t^2*w^3) =
      (phaseI*((t^2/w^2)/2-k) - (t^2/w^2)*(m-phaseI/2) -
       (t^2/w^2)*(a-phaseI)*(a-phaseI)/phaseI - (z-phaseI*k) - b*v/2) / a^2 := by
  have hi := phaseI_pos
  field_simp
  ring

theorem shift_eq (h : Scale x L α B w) (ht : 0 < t) (hn : 0 < 𝑵) (d : Momentum → ℝ)
    (b : ℝ) :
    shifted L α B w t d b =
      (phaseI*((t^2/w^2)/2-log (1/w)) - (t^2/w^2)*(𝑯 false-phaseI/2) -
       (t^2/w^2)*(𝑵-phaseI)*(𝑵-phaseI)/phaseI -
       (cost3 L α B w d-phaseI*log (1/w)) - b*trace L α B w d/2) / 𝑵^2 := by
  have hh := parts h
  rw [shifted,base,show 𝑯 true = 𝑵 - 𝑯 false by linarith only [hh]]
  exact shift_algebra h.width ht hn _ _ _ _ _

end Plume
end Moat
