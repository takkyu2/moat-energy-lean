module

public import Moat.SageLocal
public import Moat.DuneFraction

/-! # A radial floor on the union of the two endpoint supports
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
local notation "𝒅" => d D
local notation "𝒎" => Offset.mix (Z 𝑸 (Prod.snd u)) (Z 𝑸 (moved D 𝑸 (Prod.snd u)))
set_option maxHeartbeats 500000

variable (h : Both x L (p^6) (1/p) w e u D P j)
include h

theorem floors (hL : 4 ∣ L) (hd : Tame C d) (hc : 4*C ≤ 1/x)
    (hj : 𝑫 j ≠ 0 ∨ d D ≠ 0) :
    x^2 ≤ 𝑨 ∧ x^2 ≤ a₀ D 𝑸 u.2 := by
  have hx := h.pos
  have hC := zero_lt_one.trans_le hd.one
  have hp := (le_div_iff₀ hx).mp hc
  have hs : 2*x ≤ |radialIndex w (𝑺+j)| ∨ 2*x ≤ |D.1| := by
    rcases hj with hj|hj
    · have hu := end_floor hL h.toScale hd (by linarith only [hc,hC]) hj
      exact Or.inl (le_of_mul_le_mul_left (by linarith only [hu,hp]) (by positivity : 0 < 2*C))
    have hu := hd.apart _ hj
    exact Or.inr (le_of_mul_le_mul_left (by linarith only [hu,hp, mul_pos hC hx]) hC)
  have ht := abs_le.mp (h.tip_sq hL)
  have hi := h.mono (i:=2) (j:=27)
  have hh : x^2 ≤ radialIndex w (𝑺+j)^2 ∧ x^2 ≤ D.1^2 := by
    rcases hs with hs|hs <;> have hs' := pow_le_pow_left₀ (by positivity) hs 2 <;>
      rw [sq_abs] at hs' <;> constructor <;> linarith only [hs',ht.1,ht.2,hi,sq_nonneg x]
  unfold Cove.denom a₀
  exact ⟨hh.1.trans (le_add_of_nonneg_left (by positivity)),
    by linarith only [hh.2,sq_nonneg u.2,sq_nonneg (moved D 𝑸 u.2)]⟩

theorem numerator_diff (hd : Tame (1/x) d) :
    |(numerator w d j P - numerator w 0 j P) - (𝒎 (d D)-𝒎 0)| ≤ 2*x^24 := by
  have ht : Tame (1/x) 0 := by
    have hx := h.pos
    refine ⟨(one_le_div hx).mpr (by simpa using h.cap 1),?_,?_,?_,?_⟩
    · intro v; simp only [Pi.zero_apply,abs_zero];positivity
    · intro v l; simp only [Pi.zero_apply,sub_zero,abs_zero];positivity
    · simp
    · simp
  have he := h.num_diff ht
  simp only [Pi.zero_apply] at he
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h.num_diff hd),abs_le.mp he]

theorem magnitude (hd : Tame (1/x) d) :
    |numerator w d j P - numerator w 0 j P| ≤ 2/x^3 := by
  have hx := h.pos
  have ht : Tame (1/x) 0 := by
    refine ⟨(one_le_div hx).mpr (by simpa using h.cap 1),?_,?_,?_,?_⟩
    · intro v; simp only [Pi.zero_apply,abs_zero];positivity
    · intro v l; simp only [Pi.zero_apply,sub_zero,abs_zero];positivity
    · simp
    · simp
  exact (abs_sub ..).trans ((add_le_add (h.num_bound hd) (h.num_bound ht)).trans_eq (by ring))

end Sage
end Moat
