module

public import Moat.GinkgoPrice
public import Moat.GinkgoFringe

/-! # Reduction to one transverse row per total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ginkgo
open Moat.Mirror Moat.Spectral Moat.Skein Moat.Aegis
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {k u l p v P : Site L} {r a σ : ℝ} {S : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑿" => Wave (Space I (Site L))
local notation "𝑽" => volume L
local notation "𝑲" => Site L

open Moat.Chords
variable {B G : Site L → Site L → Site L → Site L → E}
    {F : Site L → Site L → Site L → Site L → ℝ}
set_option maxHeartbeats 800000

variable {f g : Site L → ℝ}
variable {T : ℝ} {m : Site L → Site L → ℝ}
    {U : Site L → Site L → Site L → E}

def row (a σ T : ℝ) (P u : 𝑲) :=
  Lime.direct σ P u + 64*Lime.left σ T P u + 9*a

theorem row_sum (ht : 0 < T) (ha : 0 ≤ a) (hσ : 0 < σ) (k u P : 𝑲) :
    ∑ l, (prop σ k u l (P-l)+a)*fringe T l (P-l) ≤ 𝑽*row a σ T P u := by
  let H := fun l : 𝑲 => PairLog.tax T u*Track.weight T l*PairLog.propagator σ l (P-l) u
  have he (l : 𝑲) : H (P-l) =
      PairLog.tax T u*Track.weight T (P-l)*PairLog.propagator σ l (P-l) u := by
    unfold H PairLog.propagator PairLog.sumSq
    rw [sub_sub_cancel,add_comm (height (P-l)^2)]
  have hh := (Equiv.subLeft P).sum_comp H
  change (∑ l, H (P-l)) = ∑ l, H l at hh
  simp_rw [he] at hh
  have hv := volume_pos L
  refine (sum_le_sum (s:=univ) fun l _ => collar_price ht ha hσ k u l (P-l)).trans_eq ?_
  simp only [sum_add_distrib,←mul_sum,hh,H,sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow,
    row,Lime.direct,Lime.left]
  field_simp
  unfold volume
  ring

theorem row_charge (ht : 0 < T) (ha : 0 ≤ a) (hσ : 0 < σ) (hm : ∀ l v, |m l v| ≤ 1)
    (U : 𝑲 → 𝑲 → 𝑲 → E) (k u P : 𝑲) :
    ∑ l, (prop σ k u l (P-l)+a)*fringe T l (P-l)*mass (send m U) k u l (P-l) ≤
      𝑽*(row a σ T P u*‖U k u P‖^2) := by
  rw [←mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (row_sum ht ha hσ k u P) (sq_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun l _ => ?_
  have hp := add_nonneg (prop_pos hσ k u l (P-l)).le ha
  have hf : 0 ≤ fringe T l (P-l) := by unfold fringe;split <;> norm_num
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp hf)
  rw [mass,send,show l+(P-l) = P by abel,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hm ..)) 2

theorem budget (ht : 0 < T) (ha : 0 ≤ a) (hσ : 0 < σ) (hm : ∀ l v, |m l v| ≤ 1)
    (U : 𝑲 → 𝑲 → 𝑲 → E) :
    charge a σ T (send m U) ≤
      𝑽 * ∑ k, ∑ u, ∑ P, row a σ T P u * ‖U k u P‖^2 := by
  simp only [charge,total,mul_sum]
  refine sum_le_sum fun k _ => sum_le_sum fun u _ => ?_
  let F := fun l v => (prop σ k u l v + a)*fringe T l v*mass (send m U) k u l v
  calc
    _ = ∑ l, ∑ P, F l (P-l) := sum_congr rfl fun l _ => ((Equiv.subRight l).sum_comp (F l)).symm
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun P _ => row_charge ht ha hσ hm U k u P

end Ginkgo
end Moat
