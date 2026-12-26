module

public import Moat.AniseResult
public import Moat.LimeRows

/-! # The two row bounds for a small momentum pair
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mint
open Moat.Shear Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k l v q P ζ : Site L}
    {r w a σ t τ e δ α β R C D : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V W : Site L → Site L → E} {F G : Site L → Site L → Site L → E}
    {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)

open Moat.Lime Moat.Anise
local notation "𝑴" => (PairLog.contact 1)

def Near (R β : ℝ) (W : Site L → Site L → E) : Prop :=
  ∀ P v, W P v ≠ 0 → gap P 0 ≤ R ∧ β ≤ height v

def cost (β R : ℝ) (P : Site L) :=
  if P ∈ Aperture.disk L R then (β^2)⁻¹ else 0

omit [NeZero L] in
theorem bound (hb : 0 < β) (hv : β ≤ height v) (σ : ℝ) (k l : Site L) :
    propagator σ k l v ≤ Briar.radial β k := by
  refine inv_anti₀ ((sq_pos_of_pos hb).trans_le (le_max_left _ _))
    ((max_le ?_ ?_).trans (le_max_right _ _))
  · unfold sumSq
    linarith only [pow_le_pow_left₀ hb.le hv 2,sq_nonneg (height k),sq_nonneg (height l)]
  unfold sumSq
  linarith only [sq_nonneg (height v),sq_nonneg (height l)]

theorem row (hb : 0 < β) (hl : 1 ≤ β*L) (hv : β ≤ height v) (σ : ℝ) (P : Site L) :
    direct σ P v ≤ 32/β := by
  refine (div_le_div_of_nonneg_right (sum_le_sum fun k _ => bound hb hv σ k (P-k))
    (volume_pos L).le).trans ?_
  rw [div_le_iff₀ (volume_pos L)]
  exact (Briar.total hb hl).trans_eq (by ring)

theorem disk (hb : 0 < β) (hR : 0 < R) (hu : R ≤ 1/2) (hl : 1 ≤ R*L) (P v : Site L) :
    ∑ k, cost β R (v+(P-k)) ≤ (36*R^2/β^2)*𝑉 := by
  simp_rw [←add_sub_assoc]
  have hh : ∑ k, cost β R (v+P-k) = ∑ k : Site L, cost β R k :=
    Equiv.sum_comp (Equiv.subLeft (v+P)) (cost β R)
  rw [hh]
  simp only [cost,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Aperture.disk_card hR hu hl)
    (by positivity : 0 ≤ (β^2)⁻¹)).trans_eq (by ring)

end Mint
end Moat
