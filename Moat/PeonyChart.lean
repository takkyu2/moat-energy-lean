module

public import Moat.PeonyPatch
public import Moat.TransferInf

/-! # The transfer difference as a single integrable chart
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Peony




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
variable {u : ℝ × ℝ} {q : Momentum} {a b c r m : ℝ}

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
local notation "𝒅" => d D
local notation "𝒎" => Offset.mix (Z 𝑸 (Prod.snd u)) (Z 𝑸 (moved D 𝑸 (Prod.snd u)))

variable {β : Transfer.Point → ℝ}
local notation "𝑩" => β (Dill.point w j P)
local notation "𝑬" => β (Transfer.atArc e (D,u))
local notation "𝒁₀" => (mix (Offset.value w P) (Offset.value w (other P j)))
local notation "𝑪" => (cost (momentum P))
local notation "𝒞" => (cost 𝑸)
local notation "𝒜" => (a₀ D 𝑸 (Prod.snd u))
local notation "𝑹" => (J 𝑸 / J (Ribbon.point e w u))
set_option maxHeartbeats 800000

def chart (d : Momentum → ℝ) (β : Transfer.Point → ℝ) (e : Arc) (U : Transfer.Chart) :=
  Transfer.rawChart d β e U - Transfer.rawChart d 0 e U

def gain (d : Momentum → ℝ) (β : Transfer.Point → ℝ) :=
  2*(Transfer.charge d β-Transfer.charge d 0)

theorem chart_eq :
    chart d β e (D,u) = Contour.density u.1 *
      ((𝒎 (d D-𝑬) - 𝒎 (d D))/𝒜 + 𝑬^2/(2*𝒞)) := by
  simp only [chart,Transfer.rawChart,Transfer.raw,Offset.mix,Zsum,Pi.zero_apply]
  ring

theorem test (hd : Profile d) (hb : Transfer.Admissible β) (e : Arc) :
    Integrable (chart d β e) fullMeasure :=
  (Transfer.raw_integrable hd hb e).sub (Transfer.zero_integrable hd e)

theorem integral (hd : Profile d) (hb : Transfer.Admissible β) :
    Offset.integral (chart d β) = gain d β := by
  have hh (e : Arc) : (∫ U, chart d β e U ∂fullMeasure) =
      (∫ U, Transfer.rawChart d β e U ∂fullMeasure) -
      ∫ U, Transfer.rawChart d 0 e U ∂fullMeasure :=
    integral_sub (Transfer.raw_integrable hd hb e) (Transfer.zero_integrable hd e)
  simp only [Offset.integral,gain,Transfer.charge,hh,sum_sub_distrib]
  ring

def change (a b c t : ℝ) := t^2-2*t*(a+b+c)

theorem mix_change (a b c t : ℝ) : change a b c t = mix a b (c-t)-mix a b c := by
  unfold change mix;ring

def trim (w : ℝ) (d : Momentum → ℝ) (β : Transfer.Point → ℝ) (j P : Site L) :=
  change (Offset.value w P) (Offset.value w (other P j)) (Offset.endpoint w d j)
      (β (Dill.point w j P)) / Cove.denom w j P

def grid (w : ℝ) (d : Momentum → ℝ) (β : Transfer.Point → ℝ) (j P : Site L) :=
  trim w d β j P + β (Dill.point w j P)^2/(2*cost (momentum P))

omit [NeZero L] in
theorem active (h : grid w d β j P ≠ 0) : 𝑩 ≠ 0 := by
  intro hz
  simp [grid,trim,change,hz] at h

end Peony
end Moat
