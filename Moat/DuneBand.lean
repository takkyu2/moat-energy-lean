module

public import Moat.CoveFixed
public import Moat.OffsetNumerator

/-! # The radial cutoff gives a lower bound for the bare energy in both charts
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dune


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

variable {l k : Site L} {C t₀ δ τ p : ℝ}
local notation "𝑺" => Duet.tip L

open Moat.Offset
local notation "𝑶" => Loam.cut p w
local notation "𝒖" => other P j
local notation "𝑯" => Scale x L (p^6) (1/p) w

local notation "𝑸" => arc e (Prod.fst u)
local notation "𝒁" => 2*Offset.value w P*Offset.value w (other P j)
local notation "𝑨" => Cove.denom w j P
local notation "𝒚" => (D,u)

variable (h : Both x L (p^6) (1/p) w e u D P j)
include h

theorem floors (hp : 𝑶 P) : x^2 ≤ 𝑨 ∧ x^2 ≤ a₀ D 𝑸 u.2 := by
  have hf := hp.2
  rw [Balsa.radial h.width,mul_comm (p^6),mul_le_mul_iff_right₀ h.width] at hf
  have hx := h.pos
  have h₁ : x ≤ |radialIndex w P| := by linarith only [h.inner,hf,hx]
  have h₂ : x ≤ |u.2| := by
    have hm : x^36 ≤ x := by simpa using h.mono (i:=1) (j:=36)
    linarith only [h.inner,hf,h.index,hm,abs_sub_abs_le_abs_sub (radialIndex w P) u.2,hx]
  have ha := pow_le_pow_left₀ hx.le h₁ 2
  have hb := pow_le_pow_left₀ hx.le h₂ 2
  rw [sq_abs] at ha hb
  unfold Cove.denom a₀
  constructor <;> linarith only [ha,hb,sq_nonneg D.1,sq_nonneg (moved D 𝑸 u.2),
    sq_nonneg (radialIndex w (other P j)),sq_nonneg (radialIndex w (𝑺+j))]

theorem shift_den (hL : 4 ∣ L) :
    |𝑨 - a₀ D 𝑸 u.2| ≤ x^26 := by
  rw [Cove.denom,a₀,abs_le]
  constructor <;> linarith only [abs_le.mp (Gauge.cell_pair h.toHit).dt,abs_le.mp (h.tip_sq hL),
    abs_le.mp h.partner_sq,h.mono (i:=27) (j:=34),h.mono (i:=27) (j:=32),
    h.drop (i:=26) (j:=27) (C:=3)]

end Dune
end Moat
