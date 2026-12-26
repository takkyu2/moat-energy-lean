module

public import Moat.DewGeom

/-! # Summing the local occupation by bounded overlap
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

theorem steps (sc : Range L N j h r d w v α μ) (hn : n ≤ j) :
    (n:ℝ)/r*N ≤ μ^2*𝑉 := by
  have hr := sc.toScale.rpos
  have hv := volume_pos L
  have hl := (sqrt_le_sqrt (show (n:ℝ) ≤ j from Nat.cast_le.mpr hn)).trans
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  have hs := pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_right hl (sqrt_nonneg _)).trans sc.step) 2
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt hr.le,sq_sqrt hv.le,
    sq_sqrt (Nat.cast_nonneg n),sq_sqrt (Nat.cast_nonneg N)] at hs
  rw [div_mul_eq_mul_div,div_le_iff₀ hr]
  linarith only [hs]

theorem tail (sc : Range L N j h r d w v α μ) : √α/w*N ≤ μ^2*𝑉 := by
  have hv := volume_pos L
  have hw := sc.wpos
  have hs := pow_le_pow_left₀ (by positivity) sc.tail 2
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt hw.le,sq_sqrt hv.le,
    sq_sqrt (sqrt_nonneg _),sq_sqrt (Nat.cast_nonneg N)] at hs
  rw [div_mul_eq_mul_div,div_le_iff₀ hw]
  linarith only [hs]

theorem load_sum (sc : Range L N j h r d w v α μ) (p : Thicket.Grid d α n)
    (hn : n ≤ j) (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N) :
    ∑ i : Fin n, Wheel.load ψ h r w (Fan.width d i) ≤ 16*μ*√𝑉 := by
  have hr := sc.toScale.rpos
  have hw := sc.wpos
  have hv := volume_pos L
  have hμ := sc.mu
  have h₁ := inverse_sum p hr hw
  have h₂ := Wheel.count_sum hψ sc.pos p.pos he n
  have hs (i : Fin n) : 0 < selected r w (Fan.width d i) :=
    sc.pos.trans_le (sc.low.trans (sc.toScale.lowest
      (by linarith only [p.pos,width_base p.pos i])))
  have ht (i : Fin n) := width_pos p.pos i
  apply le_of_sq_le_sq _ (by positivity)
  refine (cross_sum (fun i : Fin n => Wheel.load ψ h r w (Fan.width d i))
    (fun i => Fan.width d i / selected r w (Fan.width d i))
    (fun i => (Ladder.count ψ h (Fan.width d i))^2)
    (fun i => (div_pos (ht i) (hs i)).le) (fun _ => sq_nonneg _) ?_).trans
      ((mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_)
  · intro i
    rw [Wheel.load,mul_pow,div_pow,sq_sqrt (ht i).le,sq_sqrt (hs i).le]
  rw [mul_pow,mul_pow,sq_sqrt hv.le]
  rw [mul_div_assoc (3:ℝ)]
  linarith only [steps sc hn,tail sc]

end Dew
end Moat
