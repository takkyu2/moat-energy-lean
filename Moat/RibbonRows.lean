module

public import Moat.JetControl
public import Moat.RelayRect

/-! # Signed packets near a moving center and a local row estimate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ribbon
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Glide

variable {L : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b A B C : ℝ}
    {f g m : Site L → ℝ} {F J : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)}


def Short (r : ℝ) (S : Finset (Site L)) (F : Site L → Site L → ℝ) :=
  ∀ i k, k ∈ S → F i k ≠ 0 → gap k i ≤ 32*r

structure Bounded (Z S : Finset (Site L)) (B : ℝ) (F : Site L → Site L → ℝ) : Prop where
  count : ∀ k ∈ S, Few (10^8*Z.card) (fun i => F i k)
  size : ∀ i k, k ∈ S → |F i k| ≤ B/√(Z.card:ℝ)

theorem Bounded.row (hf : Bounded Z S B F) (hz : Frame r Z) (hk : k ∈ S) (i : Site L) :
    |F i k| * ∑ j, |F j k| ≤ 10^8*B^2 := by
  let U := univ.filter fun j => F j k ≠ 0
  rw [←sum_subset (subset_univ U) (fun j hj hh => by
    have he : F j k = 0 := by_contra fun hn => hh (mem_filter.mpr ⟨hj,hn⟩)
    rw [he,abs_zero]),mul_sum]
  have he (j : Site L) : |F i k| * |F j k| ≤ (B/√(Z.card:ℝ))^2 := by
    rw [sq]
    exact mul_le_mul (hf.size i k hk) (hf.size j k hk) (abs_nonneg _)
      ((abs_nonneg _).trans (hf.size j k hk))
  refine (sum_le_sum (fun j _ => he j)).trans ?_
  rw [sum_const,nsmul_eq_mul,div_pow,sq_sqrt (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_right (show (U.card:ℝ) ≤ 10^8*Z.card from hf.count k hk)
      (by positivity : 0 ≤ B^2/Z.card)).trans_eq ?_
  have := hz.pos
  field_simp

theorem Bounded.sq (hf : Bounded Z S B F) (hz : Frame r Z) (hk : k ∈ S) :
    ∑ i, F i k^2 ≤ 10^8*B^2 := by
  refine ((hf.count k hk).squares (fun i => hf.size i k hk)).trans_eq ?_
  rw [div_pow,sq_sqrt (Nat.cast_nonneg _)]
  have := hz.pos
  field_simp

theorem Bounded.mass (hf : Bounded Z S B F) (hz : Frame r Z) (ψ : Wave (Site L)) :
    ∑ i, Spectral.mass ψ (cut S (F i)) ≤ 10^8*B^2*occ ψ S := by
  refine sum_mass_le ψ _ (fun _ _ hk => by simp [cut,hk]) ?_
  intro k
  by_cases hk : k ∈ S
  · simpa only [cut,ite_eq_left hk] using hf.sq hz hk
  simp only [cut,ite_eq_right hk,zero_pow (by decide : 2 ≠ 0),sum_const_zero]
  positivity

theorem rows (hz : Frame r Z) (hf : Bounded Z R B F) (hs : Short r R F)
    (hr : R ⊆ shell L t) (ht : 0 < t) (ht' : t ≤ 1/100) (htr : t ≤ r)
    (hL : 1 ≤ t*L) (x : Site L) :
    RowBound (packets (fun i => cut R (F i)) x) (10^12*B^2*r*t) := by
  apply packet_rows
  intro i
  rw [←sum_subset (subset_univ (window i (32*r) t)) (by
    intro k _ hn
    have he : cut R (F i) k = 0 := by
      by_cases hk : k ∈ R
      · rw [cut,ite_eq_left hk]
        exact by_contra fun hh => hn (mem_filter.mpr ⟨hr hk,hs i k hk hh⟩)
      simp [cut,hk]
    rw [he,abs_zero,zero_mul])]
  refine (sum_le_sum (g:=fun _ => 10^8*B^2) (fun k _ => ?_)).trans ?_
  · by_cases hk : k ∈ R
    · simpa only [cut,ite_eq_left hk] using hf.row hz hk i
    simp only [cut,ite_eq_right hk,abs_zero,zero_mul]
    positivity
  rw [sum_const,nsmul_eq_mul]
  have he := mul_le_mul_of_nonneg_right
    (window_count i ht ht' (by linarith : t ≤ 32*r) hL) (sq_nonneg B)
  have hv := volume_pos L
  have hh := hz.1
  linarith only [he,show 0 ≤ B^2*r*t*volume L by positivity]

end Ribbon
end Moat
