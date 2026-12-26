module

public import Moat.OppositeRaw

/-! # Counting the angular support at the two stages of transfer
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l P Q : Site L} {d r t h u v x y z : ℝ}


open Moat.Localized Moat.Spectral Moat.Dual
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion}
    {S T Z Y : Finset (Site L)} {M : Family L Unit Unit}
    {a b A : ℝ} {w z : Site L}


theorem reach_bound (hd : radii d r) (ht : 0 < t) :
    t ≤ reach d r t ∧ reach d r t ≤ 10^8*(d+t/r) := by
  have hh : t ≤ t/r := (le_div_iff₀ hd.2.2.1).mpr
    (mul_le_of_le_one_right ht.le (by linarith [hd.small]))
  rw [reach,mul_div_assoc]
  constructor <;> linarith only [hh,ht,hd.1]

theorem localized_count (hd : radii d r) (ht : 0 < t) (hL : 1 ≤ t*L)
    (hs : T ⊆ shell L t) :
    ((localized T d r t).card:ℝ) ≤ 10^11*(d+t/r)*t*volume L := by
  have hv := volume_pos L
  have he := reach_bound hd ht
  by_cases hh : 1/100 ≤ reach d r t
  · refine (Side.shell_count ht.le hL ((filter_subset ..).trans hs)).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ht.le) hv.le
    linarith only [he.2,hh]
  have hc : localized T d r t ⊆ Side.cell L 0 (reach d r t) t := by
    intro k hk
    obtain ⟨ha,hb⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hs ha,by linarith,by rwa [sub_zero]⟩
  refine ((Nat.cast_le.mpr (card_le_card hc)).trans
    (Side.cell_card _ ht (by linarith) hL he.1)).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ht.le) hv.le
  linarith only [he.1,he.2,ht]

def possible (d r t : ℝ) (l : Site L) := univ.filter fun k => live d r t k l

theorem possible_size (hd : radii d r) (ht : 0 < t) (hL : 1 ≤ t*L) (hR : 1 ≤ r*L)
    (l : Site L) : ((possible d r t l).card:ℝ) ≤ 10^12*r*t*volume L := by
  have hv := volume_pos L
  have hr := hd.2.2.1
  rcases le_total (10^6*t) r with hh|hh
  · have hs : possible d r t l ⊆ window (-l) (200*r) (10^6*t) := by
      intro k hk
      have he := (mem_filter.mp hk).2
      have hg := gap_shift (k+l) 0 (-l)
      rw [add_neg_cancel_right,zero_add] at hg
      exact mem_filter.mpr ⟨mem_shell.mpr he.2.1,by linarith only [hg,he.1.2]⟩
    refine ((Nat.cast_le.mpr (card_le_card hs)).trans
      (window_count _ (by positivity) (by linarith [hd.small]) (by linarith)
        (by linarith only [hL] : 1 ≤ 10^6*t*L))).trans ?_
    linarith only [mul_pos (mul_pos hr ht) hv]
  have hs : ((possible d r t l).image (· + l)) ⊆ disk L (100*r) := by
    intro p hp
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.1.2⟩
  have hx := card_le_card hs
  rw [card_image_of_injective _ (add_left_injective l)] at hx
  have hl : 1 ≤ 100*r*L := by linarith only [hR]
  refine ((Nat.cast_le.mpr hx).trans (disk_card (by positivity) (by linarith [hd.tiny]) hl)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hh (mul_pos hr hv).le,mul_pos (mul_pos hr ht) hv]

variable {W : Data L}

def SmallOn (W : Data L) (d r t A : ℝ) :=
  ∀ k l, Thin t l → live d r t k l → |W () () k l| ≤ A

omit [NeZero L] in
theorem SmallOn.clip (hh : SmallOn W d r t A) (ha : 0 ≤ A) (k l : Site L) (hl : Thin t l) :
    (∑ i, ∑ j, |clipped d r t W i j k l|) ≤ A := by
  simp only [Fintype.sum_unique,clipped]
  split
  · exact hh k l hl (by assumption)
  rwa [abs_zero]

theorem SmallOn.charge (hh : SmallOn W d r t A) (ha : 0 ≤ A)
    (hd : radii d r) (ht : 0 < t) (hL : 1 ≤ t*L) (hR : 1 ≤ r*L) (l : Site L) (hl : Thin t l) :
    ∑ k, (∑ i, ∑ j, |clipped d r t W i j k l|)^2 ≤
      10^12*r*t*volume L*A^2 := by
  rw [←sum_subset (subset_univ (possible d r t l)) (by
    intro k _ hk
    have hn : ¬live d r t k l := fun he => hk (mem_filter.mpr ⟨mem_univ _,he⟩)
    simp [clipped,hn])]
  refine (sum_le_sum (fun k _ => pow_le_pow_left₀ (by positivity) (hh.clip ha k l hl) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (possible_size hd ht hL hR l) (sq_nonneg _)

def rangeCost (L N : ℕ) (d r t a b : ℝ) :=
  10^48*(a*√((d+t/r)*t*volume L)/(d*r) + b*√(t*N/(d*r)))

def gain (d r a : ℝ) := 10^30*a/(d*r)

theorem comm_cost (hd : radii d r) (ht : 0 < t) (ha : 0 < a) :
    8*(10^11*(d+t/r)*t*volume L)*(gain d r a)^2 ≤
      (10^48 * (a*√((d+t/r)*t*volume L)/(d*r)))^2 := by
  have hr := hd.2.2.1
  have hx := hd.1
  have hv := volume_pos L
  rw [gain]
  simp only [mul_pow,div_pow,sq_sqrt (by positivity : 0 ≤ (d+t/r)*t*volume L)]
  field_simp
  norm_num

theorem normal_cost (hd : radii d r) (ht : 0 < t)
    (hb : 0 < b) (hba : b ≤ 4*a) (hz : Slant d a Z) (N : ℕ) :
    2*(10^12*r*t*volume L*(gain d r b)^2)/Z.card * N ≤
      (10^48*(1*√(t*N/(d*r))))^2 := by
  have hr := hd.2.2.1
  have hx := hd.1
  have he := hz.pos
  have hv := volume_pos L
  rw [gain,mul_pow,one_mul,sq_sqrt (by positivity)]
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hba 2) hv.le
  have hh' : b^2*volume L ≤ 10^10*d*Z.card := by
    linarith only [hh,hz.2.2,mul_nonneg hx.le he.le]
  rw [show t*N/(d*r) = t/(d*r)*N by ring,←mul_assoc _ _ (N:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  field_simp
  linarith only [hh',mul_pos hx he]

end Opposite
end Moat
