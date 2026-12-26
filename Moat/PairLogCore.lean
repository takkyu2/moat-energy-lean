module

public import Moat.PairLogPoint

/-! # Tangent comparison integrated through the full inner disk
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


theorem core (hδ : 0 < δ) (hT : δ ≤ T) (he : 0 ≤ e) (he' : e ≤ 1)
    (hs : step L ≤ e*δ) (hB : B^2*T ≤ 1)
    (hk : height k ≤ e*δ) (hl : height l ≤ e*δ)
    (hu : |s k.2| * B ≤ e) (hv : |Chords.c k.1| * B ≤ e)
    (hr : 0 < |s l.2|) (hr' : 10^8*T ≤ |s l.2|^2)
    (hb : 10^8 ≤ B * |s l.2|) (ha : |s k.2| ≤ |s l.2|/4) (hδ' : δ ≤ 1)
    (hD : 0 ≤ D)
    (hc : ∀ t, δ ≤ t → ((disk (depth δ (k+l)) t).card:ℝ) ≤ D*t^2) :
    (∑ q ∈ disk (depth δ (k+l)) T, Trio.inverse δ (k+l) q) / 𝑉 ≤
      factor e * log (11/δ) / (π * |s l.2|) + 504*D/𝑉 := by
  let F := model (L:=L) δ (s l.1) (s l.2)
  let h := depth δ (k+l)
  have hh (q) (hq : q ∈ disk h T) :
      Trio.inverse δ (k+l) q ≤ (1+126*e)*(F (q-k)+F (k+l-q-k)) + 126*B^2*(1/h q) := by
    have ht := (mem_filter.mp hq).2
    have hm := (mul_le_mul_of_nonneg_left ht (sq_nonneg B)).trans hB
    have hp := mul_le_mul_of_nonneg_right (le_max_left e (B^2*h q)) hδ.le
    refine separate (add_nonneg (model_nonneg ..) (model_nonneg ..)) he
      (hδ.trans_le (le_depth ..)) (inv_bound hδ ..) ?_
    exact tangent hδ (he.trans (le_max_left ..)) (max_le he' hm) (hs.trans hp)
      (le_max_right ..) (hk.trans hp) (hl.trans hp) (hu.trans (le_max_left ..))
      (hv.trans (le_max_left ..)) hr (by linarith only [hr',ht]) hb ha q le_rfl
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (T/δ) (by norm_num : (1:ℝ)<2)
  have hv₀ := volume_pos L
  have h₀ := inside hδ hD (le_depth δ (k+l)) hc hT ((div_lt_iff₀ hδ).mp hj).le
  have h₁ : ∑ q, F (q-k) = ∑ q, F q := Equiv.sum_comp (Equiv.subRight k) F
  have h₂ : ∑ q, F (k+l-q-k) = ∑ q, F q :=
    (Equiv.sum_comp (Equiv.subLeft (k+l)) (fun q => F (q-k))).trans h₁
  have hh' := sum_le_sum hh
  simp only [sum_add_distrib,←mul_sum] at hh'
  refine (div_le_div_of_nonneg_right hh' hv₀.le).trans ?_
  rw [add_div]
  refine add_le_add ?_ (div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 126*B^2)).trans ?_) hv₀.le)
  · have hp (f : Site L → Site L) := sum_le_sum_of_subset_of_nonneg
      (subset_univ (disk h T)) (f:=fun q => F (f q)) (fun _ _ _ => model_nonneg ..)
    rw [mul_div_assoc,add_div]
    have hm := normalized (L:=L) hδ hδ' he he' hs (s l.1) (abs_pos.mp hr) (s_range _)
    refine (mul_le_mul_of_nonneg_left (add_le_add
      ((div_le_div_of_nonneg_right ((hp (·-k)).trans_eq h₁) hv₀.le).trans hm)
      ((div_le_div_of_nonneg_right ((hp (fun q => k+l-q-k)).trans_eq h₂) hv₀.le).trans hm))
      (by positivity)).trans_eq ?_
    unfold factor
    ring
  linarith only [mul_le_mul_of_nonneg_right hB hD]

end PairLog
end Moat
