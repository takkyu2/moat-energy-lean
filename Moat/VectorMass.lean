module

public import Moat.VectorRadial
public import Moat.AxisCost

/-! # Vector estimate for the occupation away from both coordinate axes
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

variable {s t δ d σ : ℝ} {N : ℕ} {ψ : Wave (Site L)}
    {M : Family L (Knot δ d) (Knot δ d)}

theorem vector_full (hψ : State .hard N ψ) (hm : Free M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hd' : d ≤ δ) (hσ : σ^2 = 1)
    (ht : 0 < t) (hL : 1 ≤ t*L) (hn : (N:ℝ) ≤ t*volume L)
    (j : ℕ) (hj : 3 ≤ 4^j*t) (hj' : 4^j*t ≤ 12) :
    tracePair ψ M (focus L σ δ d (4^j*t)) (focus L σ δ d (4^j*t)) ≤
      uniformFee ψ N j d t := by
  have h₀ : t ≤ 4^j*t := le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
  obtain ⟨Z,hz⟩ := sized_exists ht (h₀.trans hj') hL
  have he := (abs_le.mp (osc_bound hψ hm hδ hδ' hd hd' hσ ht hL hn hz j hj')).2
  rw [level,shell_full L hj,osc_full hψ,model_rect] at he
  unfold focus
  rw [shell_full L hj]
  exact he

def vectorCost (ψ : Wave (Site L)) (N : ℕ) (j : ℕ) (d t : ℝ) :=
  8*uniformFee ψ N j d t + 1440*cost ψ t + 7680*√d*t*volume L

theorem vector_zone (h : State .hard N ψ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hd : 0 < d) (hd' : 3*d ≤ δ) (hσ : σ^2 = 1)
    (ht : 0 < t) (ht' : t ≤ 1/4) (htd : t ≤ d) (hL : 1 ≤ t * L)
    (hn : (N : ℝ) ≤ t * volume L)
    (j : ℕ) (hj : 3 ≤ 4^j*t) (hj' : 4^j*t ≤ 12) :
    occ ψ (zone L σ δ t) ≤ vectorCost ψ N j d t := by
  have hd₁ : d ≤ 1 := by linarith
  have hb : 0 < 240*√d*t := by positivity
  have hf := grid_rows σ δ hd hd₁ ht ht' htd hL
  have he := vector_full h (free_sample _ hb hf) hδ hδ' hd (by linarith) hσ ht hL hn j hj hj'
  have hx := grid_expand h σ δ d hd ht hL hn (show t ≤ 4^j*t by linarith) hb hf
  dsimp only at hx
  have hy := sample_bound _ hb hf h.unit
  unfold vectorCost
  linarith only [grid_mass ψ σ t hd hd',he,hx,hy]

theorem vector_estimate (h : State .hard N ψ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hd' : 3*d ≤ δ)
    (hs : 0 < s) (hst : s ≤ t) (ht' : t ≤ 1/4) (htd : t ≤ d)
    (hL : 1 ≤ s * L) (hn : (N : ℝ) ≤ s * volume L)
    (j : ℕ) (hj : 3 ≤ 4^j*t) (hj' : 4^j*t ≤ 12)
    {A : ℝ} (ha : 2*vectorCost ψ N j d t ≤ A) :
    (N:ℝ) ≤ 96*√δ*s*volume L + kinetic ψ/s^2 + 80*cost ψ s + A + 18*√(s*volume L*A) := by
  have he (σ : ℝ) (hσ : σ^2 = 1) := vector_zone h hδ hδ' hd hd' hσ (hs.trans_le hst)
    ht' htd (hL.trans (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg _)))
    (hn.trans (mul_le_mul_of_nonneg_right hst (volume_pos _).le)) j hj hj'
  have hh : occ ψ (shell L s \ edges L δ s) ≤ A := by
    refine (occ_mono ψ (away hs hst (by linarith : s ≤ δ))).trans
      ((occ_union ..).trans (le_trans ?_ ha))
    rw [two_mul]
    exact add_le_add (he 1 (by norm_num)) (he (-1) (by norm_num))
  have hf := test_edges h hs hL hn (edges_subset L δ s) hh
  linarith only [hf,edges_card hδ' hs (hst.trans ht') (by linarith : s ≤ δ) hL]

end Spectral
end Moat
