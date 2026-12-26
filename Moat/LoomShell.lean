module

public import Moat.PairLogTail

/-! # No logarithmic loss for the Gram kernel of variable-width rows
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Loom
open PairLog
variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {i j : X} {p : Y} {δ B C D t a b c r s u : ℝ} {h f : X → ℝ} {j₀ : ℕ}
variable {K : X → Y → ℝ}

structure Growth (h : X → ℝ) (D : ℝ) : Prop where
  coeff : 0 ≤ D
  positive : ∀ i, 0 < h i
  count : ∀ t : ℝ, 0 < t → ((disk h t).card:ℝ) ≤ D*t^4

variable (g : Growth h D)
include g

theorem Growth.half (ht : 0 < t) :
    ∑ i ∈ disk h t \ disk h (t/2), 1/h i^3 ≤ 8*D*t := by
  have he := card_le_card (sdiff_subset (s:=disk h t) (t:=disk h (t/2)))
  have hh : ((disk h t \ disk h (t/2)).card:ℝ) ≤ D*t^4 :=
    (Nat.cast_le.mpr he).trans (g.count t ht)
  refine (sum_le_sum (g:=fun _ => 1/(t/2)^3) ?_).trans ?_
  · intro i hi
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (annulus h hi).1.le _)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1/(t/2)^3)).trans_eq
    (by field_simp;ring)

theorem Growth.start (ht : 0 < t) (hd : 0 < δ) (he : ∀ i, δ ≤ h i)
    (hj : t < 2^j₀*δ) :
    ∑ i ∈ disk h t, 1/h i^3 ≤ 16*D*t := by
  have hD := g.coeff
  induction j₀ generalizing t with
  | zero =>
    rw [pow_zero,one_mul] at hj
    have hh : disk h t = ∅ := eq_empty_of_forall_notMem (fun i hi =>
      (hj.trans_le (he i)).not_ge (mem_filter.mp hi).2)
    rw [hh,sum_empty]
    positivity
  | succ n ih =>
    rw [pow_succ'] at hj
    rw [←sum_sdiff (disk_mono h (by linarith : t/2 ≤ t))]
    exact (add_le_add (g.half ht) (ih (by positivity) (by linarith))).trans_eq (by ring)

theorem Growth.inner (ht : 0 < t) :
    ∑ i ∈ disk h t, 1/h i^3 ≤ 16*D*t := by
  obtain ⟨δ,hδ,he⟩ : ∃ δ, 0 < δ ∧ ∀ i, δ ≤ h i := by
    cases isEmpty_or_nonempty X with
    | inl hem => exact ⟨1,zero_lt_one,fun i => isEmptyElim i⟩
    | inr hn =>
      obtain ⟨i,_,hi⟩ := exists_min_image univ h univ_nonempty
      exact ⟨h i,g.positive i,fun j => hi j (mem_univ _)⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (t/δ) (by norm_num : (1:ℝ)<2)
  exact g.start ht hδ he ((div_lt_iff₀ hδ).mp hn)

theorem Growth.outer (ht : 0 < t) :
    ∑ i ∈ univ \ disk h t, (1/h i^3)/h i^2 ≤ 64*D/t := by
  have hD := g.coeff
  let u := ∑ i, h i
  have hh : disk h u = univ := filter_true_of_mem fun i hi =>
    single_le_sum (f:=h) (fun i _ => (g.positive i).le) hi
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (u/t) (by norm_num : (1:ℝ)<2)
  have he := decay_steps (h:=h) (f:=fun i => 1/h i^3)
    (fun i => one_div_nonneg.mpr (pow_nonneg (g.positive i).le 3)) ht
    (by positivity : 0 ≤ 16*D) (fun _ ha => g.inner (ht.trans_le ha)) ((div_lt_iff₀ ht).mp hn).le
  rw [hh] at he
  exact he.trans_eq (by ring)

end Loom
end Moat
