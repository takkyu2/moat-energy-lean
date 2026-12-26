module

public import Moat.PairLogMoment

/-! # The truncated inverse dispersion adds a finite term to the sharp logarithm
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace PairLog

open Moat.Atlas Moat.Chords Moat.Shear
variable {L : ℕ} [NeZero L] {k l q P : Site L}
  {r t w u a b e δ s₀ T B D A d α η : ℝ}
local notation "𝑉" => volume L


variable {v m n : Site L} {σ b₀ : ℝ}

variable {E : Type*} [NormedAddCommGroup E] {U : Site L → Site L → E}
    {F : Site L → Site L → Site L → E}

variable [InnerProductSpace ℂ E]

def weighted (a σ : ℝ) (F : Site L → Site L → Site L → E) :=
  2*total (fun k l v => (1+a*height k^2)*‖coefficient σ F k l v‖^2)

theorem excess (hσ : 0 < σ) (ha : 0 ≤ a)
    (h : ∀ k l v, ‖F k l v‖ ≤ ‖U (k+l) v‖) :
    weighted a σ F ≤ 2*total (fun k l v => ‖coefficient σ F k l v‖^2)+contact (3*a) U := by
  have hv := volume_pos L
  have hd := (moment hσ F).trans (raw_cost h)
  have he := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*a/(3*𝑉^2) by positivity)
  have hh : weighted a σ F = 2*total (fun k l v => ‖coefficient σ F k l v‖^2) +
      2*a*total (fun k l v => height k^2*‖coefficient σ F k l v‖^2) := by
    simp only [weighted,total,add_mul,one_mul,sum_add_distrib,mul_assoc,←mul_sum]
    ring
  rw [hh,add_le_add_iff_left,contact]
  simp only [←mul_sum]
  refine le_trans ?_ (he.trans ?_)
  · exact le_of_eq (by field_simp)
  exact le_of_eq (by field_simp <;> ring)

theorem truncated (hσ : 0 < σ) (hσ' : σ ≤ 1) (hw : 0 < w) (hw' : w ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1) (he₀ : e*log (1/w) ≤ 1)
    (hs : step L ≤ e*σ) (hm : 1 ≤ σ*L) (hL : 1 ≤ w*L)
    (hα : 0 < α) (J : Site L → Site L → ℝ)
    (h : ∀ k l v, ‖F k l v‖ ≤ ‖U (k+l) v‖)
    (ht : ∀ P v, U P v ≠ 0 → 10^16*radius σ v ≤ α^2)
    (hp : ∀ P v, U P v ≠ 0 →
      ∃ o k l, Arc α (e*α/10^9) σ o P k l ∧ jac o l = J P v)
    (ha : 0 ≤ a) :
    weighted a σ F ≤
      (2/𝑉) * ∑ v, ∑ P, (price (J P v) σ w v+3*a)*‖U P v‖^2 := by
  exact (excess hσ ha h).trans
    (contract hσ hσ' hw hw' he he' he₀ hs hm hL hα J h ht hp (3*a))

end PairLog
end Moat
