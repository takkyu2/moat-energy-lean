module

public import Moat.LotusNorm

/-! # Applying a uniform row majorant before the two sharp Parseval estimates
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lotus
open Moat.Spectral Moat.Chords Moat.Shear Moat.Pane
variable {L : ℕ} [NeZero L] {k u v z m j P K l : Site L}
    {X I M J E : Type} [Fintype X] [Fintype I] [Fintype M] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r a d w t b C H δ θ τ σ R : ℝ} {o : Bool} {Z W : Finset (Site L)}
    {μ : Site L → ℝ} {F : Site L → Site L → Site L → ℝ}
    {A : J → Site L → ℝ} {η : Site L → M → E}
    {Y : Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
local notation "𝑿" => Wave X
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

variable {Q : Site L → Site L × Axial.Label L → E}
    {T : Site L → Site L → E}
local notation "𝛾" => ((-(8*a)*√a:ℝ):ℂ)
local notation "𝖋" => (fun m => 𝛾 * Fennel.coeff a W F k u m)
local notation "𝑷" => (Aster.window Z b θ o)
local notation "𝓞" => (Fennel.output a μ W F 𝑷 Q)

variable {U V G : Site L → Site L → Site L → E} {q : Site L → ℝ} {B : ℝ}
local notation "𝖁" => w^3 * 𝑽^2

omit [InnerProductSpace ℂ E] in
theorem pay (ha : 0 ≤ a) (hq : ∀ u, 0 ≤ q u) (ht : 0 ≤ t)
    (hh : ∀ k u P, U k u P ≠ 0 → Ginkgo.row d σ b P u ≤ H^2*q u+t)
    (hp : ∀ k u, a*(∑ P, ‖U k u P‖^2) ≤ ∑ K, ‖V k u K‖^2) :
    a*(𝑽^2/2)*Ginkgo.bill d σ b U ≤ H^2 * cost q V + t * mass V := by
  have hv := volume_pos L
  rw [Ginkgo.bill,←mul_assoc,show a*(𝑽^2/2)*(2/𝑽^2)=a by field_simp]
  unfold mass cost
  simp only [one_mul,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun k _ => sum_le_sum fun u _ => ?_
  simp only [sum_add_distrib,←mul_sum]
  rw [←mul_assoc,←add_mul]
  have hm : 0 ≤ H^2*q u+t := add_nonneg (mul_nonneg (sq_nonneg _) (hq u)) ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp k u) hm)
  rw [mul_left_comm (H^2*q u+t)]
  refine mul_le_mul_of_nonneg_left ?_ ha
  rw [mul_sum]
  refine sum_le_sum fun P _ => ?_
  by_cases h : U k u P = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_right (hh k u P h) (sq_nonneg _)

omit [InnerProductSpace ℂ E] in
theorem increase (hc : 0 < C) (hd : 0 < d)
    (h : mass (U-V) ≤ B) (o : Bool) :
    cost (Oat.principal C o) U ≤
      (1+d)*cost (Oat.principal C o) V + (1+1/d)*C*B := by
  refine (move (fun u => (Oat.positive hc o u).1) hd U V).trans
    (add_le_add le_rfl ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((bound_weight (fun u => (Oat.positive hc o u).2) _).trans
      (mul_le_mul_of_nonneg_left h hc.le)) (by positivity)

end Lotus
end Moat
