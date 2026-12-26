module

public import Moat.PairLogSize

/-! # Summable first-order errors inside the transverse charts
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


variable {X : Type*} [Fintype X] {h f : X → ℝ} {j : ℕ}

def disk (h : X → ℝ) (t : ℝ) := univ.filter fun q => h q ≤ t

theorem disk_mono (h : X → ℝ) (ht : t ≤ u) : disk h t ⊆ disk h u :=
  fun _ hq => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hq).2.trans ht⟩

theorem annulus (h : X → ℝ) {q : X} (hq : q ∈ disk h u \ disk h t) :
    t < h q ∧ h q ≤ u := by
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hq
  exact ⟨lt_of_not_ge fun he => hn (mem_filter.mpr ⟨mem_univ _,he⟩),(mem_filter.mp hp).2⟩

theorem inside (hd : 0 < δ) (hD : 0 ≤ D) (hh : ∀ q, δ ≤ h q)
    (hc : ∀ t, δ ≤ t → ((disk h t).card:ℝ) ≤ D*t^2)
    (ht : δ ≤ t) (hj : t ≤ 2^j*δ) :
    ∑ q ∈ disk h t, 1/h q ≤ 4*D*t := by
  induction j generalizing t with
  | zero =>
    rw [pow_zero,one_mul] at hj
    obtain rfl := le_antisymm ht hj
    refine (sum_le_sum (fun q _ => one_div_le_one_div_of_le hd (hh q))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (hc δ le_rfl) (by positivity)).trans ?_
    field_simp
    linarith only [hD]
  | succ j ih =>
    have hp := hd.trans_le ht
    by_cases ha : δ ≤ t/2
    · rw [←sum_sdiff (disk_mono h (show t/2 ≤ t by linarith))]
      rw [pow_succ'] at hj
      have hm := ih ha (by linarith only [hj])
      refine (add_le_add (sum_le_sum fun q hq =>
        one_div_le_one_div_of_le (by positivity) (annulus h hq).1.le) hm).trans ?_
      rw [sum_const,nsmul_eq_mul]
      have hb := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card
        (sdiff_subset (s:=disk h t) (t:=disk h (t/2))))).trans (hc t ht)
      refine (add_le_add (mul_le_mul_of_nonneg_right hb (by positivity)) le_rfl).trans_eq ?_
      field_simp
      ring
    refine (sum_le_sum (fun q _ => one_div_le_one_div_of_le
      (by positivity : 0 < t/2) ((le_of_not_ge ha).trans (hh q)))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (hc t ht) (by positivity)).trans ?_
    field_simp
    linarith only [hD]

end PairLog
end Moat
