module

public import Moat.LotusResult
public import Moat.SageCompare

/-! # Comparing the sampled recoil with its arc value in a double cell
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

theorem recoil (hb : Dill.Tame C β) (hc : C ≤ 1/x) :
    |𝑩-𝑬| ≤ x^35 := by
  have hx := h.pos
  refine (hb.change ..).trans ?_
  have hn : ‖Dill.point w j P - Transfer.atArc e (D,u)‖ ≤ x^36 := by
    rw [Prod.norm_def,Prod.norm_def]
    refine max_le (Offset.close h.toScale h.offset) (max_le ?_ ?_)
    · change ‖land P-𝑸‖ ≤ _
      rw [norm_sub_rev]
      exact h.params.move.trans h.mono
    change ‖radialIndex w P-u.2‖ ≤ _
    rw [Real.norm_eq_abs]
    exact h.index
  exact (mul_le_mul hc hn (norm_nonneg _) (by positivity)).trans_eq (by field_simp)

theorem floors (hL : 4 ∣ L) (hb : Dill.Tame C β) (hc : 4*C ≤ 1/x)
    (hj : 𝑩 ≠ 0 ∨ 𝑬 ≠ 0) :
    x^2 ≤ 𝑨 ∧ x^2 ≤ 𝒜 := by
  rcases hj with hj|hj
  · exact Sage.floors h hL (Dill.tame_slice hb (land P) (radialIndex w P)) hc (Or.inl hj)
  exact Sage.floors h hL (Dill.tame_slice hb 𝑸 u.2) hc (Or.inr hj)

theorem combined (hd : Tame C d) (hb : Dill.Tame C β) (hc : 4*C ≤ 1/x) :
    |𝑫 j-𝑩| ≤ 1/x ∧ |d D-𝑬| ≤ 1/x ∧ |(𝑫 j-𝑩)-(d D-𝑬)| ≤ x^28 := by
  have hx := h.pos
  have hC := hb.pos
  have hi : C ≤ 1/x := by linarith only [hc,hC]
  have hh : |𝑫 j-d D| ≤ x^35 :=
    (hd.change _ _).trans ((mul_le_mul hi (Offset.close h.toScale h.offset)
      (norm_nonneg _) (by positivity)).trans_eq (by field_simp))
  have ht := recoil h hb hi
  refine ⟨(abs_sub ..).trans ((add_le_add (hd.bound _) (hb.bound _)).trans ?_),
    (abs_sub ..).trans ((add_le_add (hd.bound _) (hb.bound _)).trans ?_),?_⟩
  · linarith only [hc,hC]
  · linarith only [hc,hC]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp ht,h.drop (i:=28) (j:=35) (C:=2)]

end Peony
end Moat
