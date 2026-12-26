module

public import Moat.PairLogRow

/-! # A shifted two-axis bound uniform in cutoffs and volume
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

theorem arc (hσ : 0 < σ) (hσ' : σ ≤ 1) (hw : 0 < w) (hw' : w ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1) (he₀ : e*log (1/w) ≤ 1)
    (hs : step L ≤ e*σ) (hm : 1 ≤ σ*L) (hL : 1 ≤ w*L)
    (hα : 0 < α) (hT : 10^16*radius σ v ≤ α^2)
    {o : Bool} (ha : Arc α (e*α/10^9) σ o P k l) :
    row σ w P v ≤ price (jac o l) σ w v := by
  obtain ⟨hk,hl,hg,hk',hc,hj⟩ := ha
  have hr := hα.trans_le hj
  have hu : jac o l ≤ 1 := s_range _
  have h₁ := mul_le_mul_of_nonneg_left hj he
  have h₂ := mul_le_of_le_one_right he hu
  have h₃ := mul_le_of_le_one_right (mul_nonneg he hα.le) hσ'
  have h₄ := mul_le_mul_of_nonneg_right (h₁.trans h₂) hσ.le
  have hv : gap (P-l) k ≤ 2*gap P (k+l) := by
    simpa only [←sub_eq_add_neg,add_sub_cancel_right] using gap_shift P (k+l) (-l)
  rw [←rotate o,show turn o P = turn o (P-l) + turn o l by rw [←turn_add,sub_add_cancel]]
  refine estimate hσ hw hw' (hT.trans (pow_le_pow_left₀ hα.le hj 2)) he he' he₀
    hs hm hL ?_ ?_ ?_ ?_ hr rfl
  · rw [turn_height]
    linarith only [change_g (P-l) k,hv,hg,hk,h₄,mul_nonneg he hσ.le]
  · rw [turn_height]
    linarith only [hl,h₄,mul_nonneg he hσ.le]
  · change 10^8*jac o (P-l) ≤ _
    linarith only [(perturb o k (P-l)).1,hv,hg,hk',h₁,h₃,mul_nonneg he hα.le]
  linarith only [(perturb o k (P-l)).2,hv,hg,hc,h₁,h₃,mul_nonneg he hα.le]

omit [NeZero L] in
theorem symmetric (σ w : ℝ) (k l v : Site L) :
    meter σ w k l v = meter σ w l k v := by
  rw [meter,meter,add_comm (Track.weight w k),propagator,propagator,sumSq,sumSq,
    add_comm (height k^2)]

omit [NeZero L] in
theorem meter_nonneg (σ w : ℝ) (k l v : Site L) :
    0 ≤ meter σ w k l v := by unfold meter tax Track.weight propagator sumSq;positivity

end PairLog
end Moat
