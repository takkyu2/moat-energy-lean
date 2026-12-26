module

public import Moat.DillChart
public import Moat.OffsetCover
public import Moat.TansyEnd

/-! # Support and two-sided radial bounds for the lattice four-body coefficient
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dill
open Moat.Contour Moat.Transfer
open Moat.LZ hiding gap
variable {C H D x w a p r : ℝ} {β : Transfer.Point → ℝ}
    {v q : Momentum} {t : ℝ}
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

open Moat.Chords Moat.Shear Moat.Tiles Moat.Ribbon Moat.Balsa
variable {L : ℕ} [NeZero L] {i o : Bool} {k u l m j ζ v₀ : Site L}
    {e τ δ θ b h : ℝ} {A Z W : Finset (Site L)}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑺" => spin L o i

local notation "𝑫" => Offset.location
local notation "𝒄" => (C*w)

def point (w : ℝ) (j u : 𝑲) : Transfer.Point :=
  (𝑫 w j,land u,radialIndex w u)

def sample (w : ℝ) (β : Transfer.Point → ℝ) (o i : Bool) (j u : 𝑲) :=
  β (point w (spin L o i j) (spin L o i u))

omit [NeZero L] in
theorem size (h : Tame C β) (hp : sample w β o i j u ≠ 0) :
    ‖𝑫 w (𝑺 j)‖ ≤ C ∧ |radialIndex w (𝑺 u)| ≤ C :=
  ⟨(h.size hp).1,(h.size hp).2.2⟩

omit [NeZero L] in
theorem apart (h : Tame C β) (hp : sample w β o i j u ≠ 0) :
    1/C ≤ |(𝑫 w (𝑺 j)).1| ∧ 1/C ≤ |radialIndex w (𝑺 u)| :=
  ⟨(h.apart hp).1.1,(h.apart hp).2.2.1⟩

theorem remote (h : Tame C β) (hp : sample w β o i j u ≠ 0) :
    ∀ d, 1/C ≤ jac d u := by
  have hh := (h.apart hp).2.1
  rw [(actual_rep _).1.2,(actual_rep _).2.2] at hh
  have he : ∀ d, 1/C ≤ jac d (𝑺 u) := by
    rintro (_|_)
    · exact hh.2
    exact hh.1
  have hu : ∀ d, 1/C ≤ jac d (turn o u) := by
    intro d
    have hj := he d
    cases i
    · exact hj
    exact hj.trans_eq (Sill.jac_neg ..)
  intro d
  cases o
  · exact hu d
  cases d
  · exact hu true
  exact hu false

theorem radial (h : Tame C β) (hw : 0 < w) (hp : sample w β o i j u ≠ 0) :
    w/C ≤ height u ∧ height u ≤ C*w := by
  rw [←spin_height o i,Offset.height_eq hw,mul_comm C,div_eq_mul_one_div]
  exact ⟨mul_le_mul_of_nonneg_left (apart h hp).2 hw.le,
    mul_le_mul_of_nonneg_left (size h hp).2 hw.le⟩

omit [NeZero L] in
theorem small (h : Tame C β) (hw : 0 < w) (hp : sample w β o i j u ≠ 0) :
    ‖Tiles.land (𝑺 j)‖ ≤ 𝒄 := by
  rw [Offset.scaled hw,norm_smul,Real.norm_eq_abs,abs_of_pos hw,mul_comm]
  exact mul_le_mul_of_nonneg_right (size h hp).1 hw.le

theorem short (h : Tame C β) (hw : 0 < w) (hp : sample w β o i j u ≠ 0) :
    gap j 0 ≤ 4*𝒄 := by
  rw [←Tansy.turn_zero o i j]
  exact (Offset.gap_land _).trans (mul_le_mul_of_nonneg_left (small h hw hp) (by norm_num))

end Dill
end Moat
