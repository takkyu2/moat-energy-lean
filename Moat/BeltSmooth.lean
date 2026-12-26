module

public import Moat.BeltPartition

/-! # The smoothed windows remain a subpartition and retain an exact interior plateau
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Belt
open Moat.Chords Moat.Ascent Moat.Trio
variable {L N : ℕ} [NeZero L] {i j : Fin N} {k q : Site L}
    {x z ε δ β R b C : ℝ}


def total (N : ℕ) (ε δ β : ℝ) (k : Site L) := ∑ i : Fin N, slot ε δ β i k

theorem nonneg (he : 0 < ε) (hd : 0 < δ) (β : ℝ) (i : Fin N) (k : Site L) :
    0 ≤ slot ε δ β i k :=
  sum_nonneg fun _ _ => mul_nonneg (Ray.law_nonneg ..) (raw_good he hd _ _ _).1

theorem average (N : ℕ) (ε δ β : ℝ) (k : Site L) :
    total N ε δ β k =
      ∑ v, Ray.law (Cloud.part L δ) v * ∑ i : Fin N, raw ε δ β i (k+v) := by
  simp only [total,slot,Trio.band,Trio.average,mul_sum]
  rw [sum_comm]

theorem limited (hd : 0 < δ) (hd' : δ ≤ 1/20) (N : ℕ) (ε β : ℝ) (k : Site L) :
    total N ε δ β k ≤ 1 := by
  rw [average]
  exact (sum_le_sum fun v _ => mul_le_of_le_one_right (Ray.law_nonneg ..)
    (sum_le _ _ _ _ _)).trans_eq (Ray.spread hd hd').1

theorem shift (hd : 0 < δ) (hd' : δ ≤ 1/20) {v : Site L}
    (hv : Ray.law (Cloud.part L δ) v ≠ 0) (k : Site L) :
    height (k+v) ≤ height k + 2*δ ∧ height k ≤ height (k+v) + 2*δ := by
  have h : gap (k+v) k ≤ 2*δ := by
    simpa only [zero_add,add_comm v k] using (gap_shift v 0 k).trans
      (mul_le_mul_of_nonneg_left (Ray.contains hd hd' v hv) (by norm_num))
  exact ⟨(change_g ..).trans (by linarith only [h]),
    (change_g ..).trans (by linarith only [gap_comm k (k+v),h])⟩

theorem full (hd : 0 < δ) (hd' : δ ≤ 1/20) (hβ : β ≤ 1) (hn : 1 ≤ pay ε δ N)
    (hk : pay ε δ 0 + 4*δ ≤ height k) (hk' : height k < β-4*δ) :
    total N ε δ β k = 1 := by
  rw [average]
  refine (sum_congr rfl ?_).trans (Ray.spread hd hd').1
  intro v _
  by_cases hv : Ray.law (Cloud.part L δ) v = 0
  · rw [hv,zero_mul]
  have ht := shift hd hd' hv k
  rw [sum_eq hd hβ hn _ (by rw [edge]; linarith only [ht,hk])
    (by linarith only [ht,hk']),mul_one]

end Belt
end Moat
