module

public import Moat.SideCells

/-! # Summability of squared inverse separations on the grid
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Side
open Moat.Chords
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v : ℝ}


def inverseBand (d u : ℝ) (k : Site L) :=
  if |s k.2| ≤ 19/20 then 1/(d+|s k.2-u|) else 0

omit [NeZero L] in
theorem ib_pos (hd : 0 < d) (u : ℝ) (k : Site L) : 0 ≤ inverseBand d u k := by
  unfold inverseBand
  split <;> positivity

theorem band_card (u : ℝ) (ht : 0 < t) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L)
    (htd : t ≤ d) (j : ℕ) :
    ∑ k ∈ cell L u (2^j*d) t, (inverseBand d u k)^2 ≤
      120*t*volume L/d - 96*t*volume L/(2^j*d) := by
  have hv := volume_pos L
  have hd := ht.trans_le htd
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    have hh (k : Site L) : (inverseBand d u k)^2 ≤ (1/d)^2 := by
      apply pow_le_pow_left₀ (ib_pos hd ..)
      unfold inverseBand
      split
      · exact one_div_le_one_div_of_le hd (le_add_of_nonneg_right (abs_nonneg _))
      positivity
    refine (sum_le_sum fun k _ => hh k).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (cell_card u ht ht' hL htd) (sq_nonneg _)).trans_eq
      (by field_simp;ring)
  | succ j ih =>
    let r := (2:ℝ)^j*d
    have hr : d ≤ r := le_mul_of_one_le_left hd.le (one_le_pow₀ (by norm_num))
    have hr₀ := hd.trans_le hr
    rw [pow_succ',mul_assoc]
    have h₀ : cell L u r t ⊆ cell L u (2*r) t := by
      intro k hk
      obtain ⟨ha,hb,hc⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨ha,hb,by linarith⟩
    rw [←sum_sdiff h₀]
    have h₁ (k : Site L) (hk : k ∈ cell L u (2*r) t \ cell L u r t) :
        inverseBand d u k ^ 2 ≤ (1/r)^2 := by
      obtain ⟨hk',hn⟩ := mem_sdiff.mp hk
      obtain ⟨ha,hb,_⟩ := mem_filter.mp hk'
      have hc : r ≤ |s k.2-u| := le_of_not_ge (fun he => hn (mem_filter.mpr ⟨ha,hb,he⟩))
      rw [inverseBand,ite_eq_left hb]
      exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hr₀ (by linarith)) 2
    refine (add_le_add (sum_le_sum h₁) ih).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hc := (Nat.cast_le (α:=ℝ) |>.mpr
      (card_le_card (sdiff_subset (s:=cell L u (2*r) t) (t:=cell L u r t)))).trans
      (cell_card u ht ht' hL (by linarith))
    refine (add_le_add (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) le_rfl).trans_eq ?_
    unfold r
    field_simp
    ring

theorem band_sum (u : ℝ) (ht : 0 < t) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L) (htd : t ≤ d) :
    ∑ k ∈ shell L t, (inverseBand d u k)^2 ≤ 120*t*volume L/d := by
  have hd := ht.trans_le htd
  have hv := volume_pos L
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((1+|u|)/d) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ hd] at hj
  have he : cell L u (2^j*d) t ⊆ shell L t := filter_subset _ _
  rw [←sum_subset he (by
    intro k hk hn
    have hh : ¬ |s k.2| ≤ 19/20 := fun hs => hn
      (mem_filter.mpr ⟨hk,hs,(abs_sub ..).trans
        ((add_le_add (s_range _) le_rfl).trans hj.le)⟩)
    simp [inverseBand,hh])]
  exact (band_card u ht ht' hL htd j).trans (sub_le_self _ (by positivity))

end Side
end Moat
