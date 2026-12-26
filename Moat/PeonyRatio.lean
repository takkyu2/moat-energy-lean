module

public import Moat.PeonyNumerator

/-! # Chart Jacobian error for the combined signed change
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

variable (h : Both x L (p^6) (1/p) w e u D P j)
include h

local notation "𝒩" => (𝒁₀ (𝑫 j-𝑩) - 𝒁₀ (𝑫 j))
local notation "𝒯" => (𝒎 (d D-𝑬) - 𝒎 (d D))

local notation "𝑮" => (𝒩/𝑨 + 𝑩^2/(2*𝑪))
local notation "𝒈" => (𝒯/𝒜 + 𝑬^2/(2*𝒞))

theorem ratio (hL : 4 ∣ L) (hd : Tame C d) (hb : Dill.Tame C β) (hc : 4*C ≤ 1/x) :
    |𝑹 * 𝑮 - 𝒈| ≤ x^18 := by
  have hx := h.pos
  have hC := hb.pos
  obtain ⟨ha,ha'⟩ := third h hL hd hb hc
  obtain ⟨hh,hh'⟩ := fourth h hb (by linarith only [hc,hC])
  have he : |(𝑹 - 1) * 𝑮| ≤ x^19 := by
    rw [abs_mul]
    have hg : |𝑮| ≤ 3/x^5 := by
      have hu := one_div_le_one_div_of_le (pow_pos hx 5) (h.mono (i:=3) (j:=5))
      refine (abs_add_le ..).trans ((add_le_add ha (hh.trans hu)).trans_eq ?_)
      ring
    refine (mul_le_mul h.ratio hg (abs_nonneg _) (by positivity)).trans ?_
    rw [show x^390*(3/x^5)=3*x^385 by field_simp]
    exact h.drop
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp ha',abs_le.mp hh',
    h.drop (i:=18) (j:=19) (C:=7)]

end Peony
end Moat
