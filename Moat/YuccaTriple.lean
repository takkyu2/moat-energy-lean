module

public import Moat.SeaweedFit
public import Moat.LotusNorm

/-! # The shifted three-leg coefficient only costs unweighted mass
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Yucca
open Moat.Chords Moat.Spectral
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {σ r a t H : ℝ} {F U G : Site L → Site L → Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
set_option maxHeartbeats 800000

open Moat.PairLog
open Moat.Skein (shiftV tripleSum)

omit [NeZero L] in
theorem three (x y z : E) :
    ‖x+y+z‖^2 ≤ 4*‖x‖^2 + 4*‖y‖^2 + 2*‖z‖^2 := by
  linarith only [Skein.add_le x y,Skein.add_le (x+y) z]

theorem cycles (F : 𝑲 → 𝑲 → 𝑲 → E) :
    total (fun k l v => ‖triple F k l v‖^2) ≤ 10*Lotus.mass F := by
  refine le_trans (b:=total (fun k l v =>
      4*‖F k l v‖^2 + 4*‖F l v k‖^2 + 2*‖F v k l‖^2))
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => three ..) ?_
  have ha := rotate_three (fun k l v => ‖F k l v‖^2)
  have hb := rotate_three (fun k l v => ‖F l v k‖^2)
  simp only [PairLog.total,Lotus.mass,Lotus.cost,one_mul,sum_add_distrib,←mul_sum] at ha hb ⊢
  linarith only [ha,hb]

theorem trimer (hσ : 0 < σ) (F : 𝑲 → 𝑲 → 𝑲 → E) :
    𝑽^2*tripleSum (shiftV (coefficient σ F)) ≤ 10*Lotus.mass F := by
  refine le_trans ?_ (Yucca.cycles F)
  simp only [tripleSum,total,mul_sum]
  refine sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun v _ => ?_
  have hp : height k^2*propagator σ k l v ≤ 1 := by
    rw [propagator,←div_eq_mul_inv]
    exact (div_le_one ((sq_pos_of_pos hσ).trans_le (le_max_left ..))).mpr
      (PairLog.lower σ k l v).2.1
  have hv := volume_pos L
  have hq : 0 ≤ propagator σ k l v := by unfold propagator; positivity
  simp only [shiftV,coefficient,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  have hg : g (momentum k)^2 = height k^2 := (sq_abs _).symm
  rw [div_pow,hg]
  calc
    _ = (height k^2*propagator σ k l v)^2*‖triple F k l v‖^2 := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) hp)

end Yucca
end Moat
