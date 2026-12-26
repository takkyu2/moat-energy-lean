module

public import Moat.InnerRows
public import Moat.VectorMass

/-! # Combining the improved angular and radial estimates in the interior
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spectral
open Moat.Dual

variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]

open Moat.Chords

variable {s t δ d q : ℝ} {N : ℕ} {ψ : Wave (Site L)}
    {M : Family L (Knot δ d) (Knot δ d)}

def innerCost (ψ : Wave (Site L)) (N : ℕ) (j : ℕ) (δ d t q : ℝ) :=
  16*(uniformFee ψ N j d q + 480*√(d/√δ)*cost ψ t + 180*cost ψ d) +
    20480*(d/√δ)*t*volume L + 6440*(kinetic ψ/t^2)

theorem inner_zone {σ : ℝ} (h : State .hard N ψ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hd : 0 < d) (hd' : 6*d ≤ δ) (hσ : σ^2 = 1)
    (htd : t ≤ d) (hq : 0 < q) (hqt : q ≤ t) (hL : 1 ≤ q * L)
    (hn : (N : ℝ) ≤ q * volume L)
    (j : ℕ) (hj : 3 ≤ 4^j*q) (hj' : 4^j*q ≤ 12) :
    occ ψ (zone L σ δ t) ≤ innerCost ψ N j δ d t q := by
  have ht := hq.trans_le hqt
  have hl := hL.trans (mul_le_mul_of_nonneg_right hqt (Nat.cast_nonneg _))
  have hb : 0 < 320*(d/√δ)*t := by positivity
  have hf := inner_rows σ hδ hd hd' ht htd hl
  have hm := free_sample _ hb hf
  have hk := sample_sym ψ (focus L σ δ d t) (grid σ) hb
  have he := vector_full h hm hδ hδ' hd (by linarith) hσ hq hL hn j hj hj'
  have h₁ := (abs_le.mp (inner_telescope h hm σ hk hδ hd hd' ht hl htd le_rfl)).1
  have ho : Overlap (I := Knot δ d) (L := L) (grid σ) 5 := grid_overlap _ _ hd
  have h₂ := (abs_le.mp ((model_price h hm ho ho (by norm_num) univ).telescope hk
    (by norm_num) hd (hL.trans (mul_le_mul_of_nonneg_right (hqt.trans htd) (Nat.cast_nonneg _)))
    (hn.trans (mul_le_mul_of_nonneg_right (hqt.trans htd) (volume_pos _).le)) (by linarith : d ≤ 4^j*q)
    (subset_univ _))).1
  have hfocus (a : ℝ) : (fun i : Knot δ d => cut (shell L a) (grid σ i)) = focus L σ δ d a := rfl
  simp only [level,model_rect,hfocus] at h₁ h₂
  have hy := sample_bound _ hb hf h.unit
  have hw := mask_tail ψ _ ho ht
  have hm₀ := cut_smaller ψ (I := Knot δ d) (grid σ) (shell L t)
  have ha := absorb (kinetic_nonneg ψ) (maskMass_nonneg ψ (I := Knot δ d) (grid σ)) t
  rw [show 40 * √(kinetic ψ*maskMass ψ (I := Knot δ d) (grid σ))/t =
    2 * (20 * √(kinetic ψ*maskMass ψ (I := Knot δ d) (grid σ))/t) by ring] at ha
  have hfoc (i : Knot δ d) : cut (shell L t) (grid σ i) = focus L σ δ d t i := rfl
  simp only [hfoc] at hw hm₀
  unfold innerCost
  linarith only [grid_mass ψ σ t hd (by linarith : 3*d ≤ δ),he,h₁,h₂,hy,hw,hm₀,ha]

theorem inner_estimate (h : State .hard N ψ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hd' : 6*d ≤ δ)
    (hs : 0 < s) (hst : s ≤ t) (ht' : t ≤ 1/4) (htd : t ≤ d)
    (hq : 0 < q) (hqs : q ≤ s) (hL : 1 ≤ q * L) (hn : (N : ℝ) ≤ q * volume L)
    (j : ℕ) (hj : 3 ≤ 4^j*q) (hj' : 4^j*q ≤ 12)
    {A : ℝ} (ha : 2*innerCost ψ N j δ d t q ≤ A) :
    (N:ℝ) ≤ 96*√δ*s*volume L + kinetic ψ/s^2 + 80*cost ψ s + A + 18*√(s*volume L*A) := by
  have he (σ : ℝ) (hσ : σ^2 = 1) := inner_zone h hδ hδ' hd hd' hσ htd hq
    (hqs.trans hst) hL hn j hj hj'
  have hh : occ ψ (shell L s \ edges L δ s) ≤ A := by
    refine (occ_mono ψ (away hs hst (by linarith : s ≤ δ))).trans
      ((occ_union ..).trans (le_trans ?_ ha))
    rw [two_mul]
    exact add_le_add (he 1 (by norm_num)) (he (-1) (by norm_num))
  have hf := test_edges h hs (hL.trans (mul_le_mul_of_nonneg_right hqs (Nat.cast_nonneg _)))
    (hn.trans (mul_le_mul_of_nonneg_right hqs (volume_pos _).le)) (edges_subset L δ s) hh
  linarith only [hf,edges_card hδ' hs (hst.trans ht') (by linarith : s ≤ δ)
    (hL.trans (mul_le_mul_of_nonneg_right hqs (Nat.cast_nonneg _)))]

end Spectral
end Moat
