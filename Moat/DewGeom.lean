module

public import Moat.DewPoint

/-! # Truncated geometric sums retain the endpoint scale
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dew
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan
open Moat.Ladder Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}


open Moat.Thicket
variable {μ G ρ K H x y z₀ ξ β ε : ℝ}
    {I : Type} [Fintype I] [Nonempty I]
local notation "𝑉" => volume L
local notation "𝒕" => selected r w τ
local notation "𝒄" => Ladder.count ψ h τ

theorem growth {F : ℕ → ℝ} (hF : 0 ≤ F 0)
    (he : ∀ i, 4*F i ≤ 3*F (i+1)) (n : ℕ) :
    ∑ i : Fin n, F i ≤ 3*F n := by
  rw [Fin.sum_univ_eq_sum_range F]
  refine (sum_le_sum (g:=fun i => 3*(F (i+1)-F i)) fun i _ => by
    linarith only [he i]).trans ?_
  rw [←mul_sum,sum_range_sub F]
  linarith only [hF]

theorem sqrt_sum (p : Thicket.Grid d α n) :
    ∑ i : Fin n, √(Fan.width d i) ≤ 3*√α := by
  rw [←p.endEq]
  apply growth (F:=fun i => √(Fan.width d i)) (sqrt_nonneg _)
  intro i
  rw [Wheel.width_next,Side.sqrt_next (width_pos p.pos i)]
  linarith only [sqrt_nonneg (Fan.width d i)]

theorem fourth_sum (p : Thicket.Grid d α n) :
    ∑ i : Fin n, √(√(Fan.width d i)) ≤ 3*√(√α) := by
  rw [←p.endEq]
  apply growth (F:=fun i => √(√(Fan.width d i))) (sqrt_nonneg _)
  intro i
  rw [Wheel.width_next,Side.sqrt_next (width_pos p.pos i),sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have he : 4 ≤ 3*√(2:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_right he (sqrt_nonneg _)).trans_eq (mul_assoc ..)

theorem angle_sum (p : Thicket.Grid d α n) :
    ∑ i : Fin n, Spoke.angular d (Fan.width d i) ≤ 5 := by
  simp only [Spoke.angular,sum_add_distrib]
  have hu : √α ≤ 1 := sqrt_le_one.mpr (by linarith [p.small])
  linarith only [sqrt_sum p,Wheel.tail_sum p.pos n,hu]

theorem inverse_sum (p : Thicket.Grid d α n) (hr : 0 < r) (hw : 0 < w) :
    ∑ i : Fin n, Fan.width d i/selected r w (Fan.width d i) ≤ (n:ℝ)/r+3*√α/w := by
  refine (sum_le_sum (fun (i : Fin n) _ => Wheel.inverse hr hw (width_pos p.pos i))).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←sum_div,
    ←mul_div_assoc,mul_one]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (sqrt_sum p) hw.le)

end Dew
end Moat
