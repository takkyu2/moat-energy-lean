module

public import Moat.OffsetLimit

/-! # Two legs by the carrier force the third out of the tube
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Barb

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L]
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

open Offset Gauge TripleSquare

local notation "𝑫" => TripleSquare.dispersion (Tiles.mass w)
local notation "𝓩" => zed α B w
local notation "𝜺" => endpointAt w d
local notation "𝓢" => source α B w d
local notation "𝓖" => legs 𝑺 𝑫
variable {A a₁₀ : ℝ} {T : Duet.Kernel L}

theorem low (hL : 4 ∣ L) (h : Scale x L α B w) (hj : closeToTip x w j) :
    jac false (𝑺+j) ≤ x := by
  rw [jac_rep (carrier_rep hL j)]
  simp only [Bool.false_eq_true,↓reduceIte,Prod.snd_add,Q,zero_add]
  exact abs_sin_le_abs.trans ((dy_le _).trans ((Offset.near h hj).trans
    (by simpa using h.mono (i:=1) (j:=793))))

theorem gone (hL : 4 ∣ L) (h : Scale x L α B w) (hj : closeToTip x w j) :
    ¬Far α B w (𝑺+j) := by
  intro hp
  linarith only [low hL h hj,h.inner,h.pos,hp.1 false]

theorem shifted (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame (1/x) d)
    (hj : closeToTip x w j) (he : endpointAt w d p ≠ 0) :
    ¬Far α B w (other p j) := by
  have h₁ := low hL h (end_local h hd (j:=p-𝑺) he)
  rw [add_sub_cancel] at h₁
  have h₂ : ‖land j‖ ≤ x := (Offset.near h hj).trans
    (by simpa using h.mono (i:=1) (j:=793))
  intro hp
  linarith only [h₁,h₂,(abs_le.mp (jac_move p j false)).2,h.inner,h.pos,hp.1 false]

omit [NeZero L] in
theorem twice (p j : Site L) : other (other p j) j = p := by unfold other;abel

end Barb
end Moat
