module

public import Moat.DuneExact
public import Moat.SageLocal
public import Moat.DuneFraction

/-! # The difference of transfer integrals at zero recoil
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sage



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


local notation "𝑫" => Offset.endpoint w d
local notation "𝑭" => Far (p^6) (1/p) w
local notation "𝒎" => Offset.mix (Z 𝑸 (Prod.snd u)) (Z 𝑸 (moved D 𝑸 (Prod.snd u)))
set_option maxHeartbeats 500000

def chart (d : Momentum → ℝ) (e : Arc) (U : Momentum × ℝ × ℝ) :=
  Transfer.rawChart d 0 e U - Transfer.rawChart 0 0 e U

theorem chart_eq (e : Arc) (D : Momentum) (u : ℝ × ℝ) (d : Momentum → ℝ) :
    chart d e (D,u) = Contour.density u.1 *
      ((mix (Z (arc e u.1) u.2) (Z (arc e u.1) (moved D (arc e u.1) u.2)) (d D) -
        mix (Z (arc e u.1) u.2) (Z (arc e u.1) (moved D (arc e u.1) u.2)) 0) /
        a₀ D (arc e u.1) u.2) := by
  simp only [chart,Transfer.rawChart,Transfer.raw,Offset.mix,Zsum,Pi.zero_apply]
  ring

theorem test (hd : Profile d) (e : Arc) : Integrable (chart d e) fullMeasure :=
  (Transfer.zero_integrable hd e).sub (Transfer.zero_integrable Dune.zero_profile e)

theorem integral (hd : Profile d) :
    Offset.integral (chart d) = 2*(Transfer.charge d 0 - Transfer.charge 0 0) := by
  have hh (e : Arc) : (∫ U, chart d e U ∂fullMeasure) =
      (∫ U, Transfer.rawChart d 0 e U ∂fullMeasure) -
      ∫ U, Transfer.rawChart 0 0 e U ∂fullMeasure :=
    integral_sub (Transfer.zero_integrable hd e) (Transfer.zero_integrable Dune.zero_profile e)
  simp only [Offset.integral,Transfer.charge,hh,sum_sub_distrib]
  ring

end Sage
end Moat
