module

public import Moat.GridMask

/-! # An all-state bound for the occupation of the interior of a thin shell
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
variable {δ d σ s t : ℝ} {N : ℕ} {ψ : Wave (Site L)}

theorem pairCost_nonneg (ψ : Wave (Site L)) (N : ℕ) (s t δ d : ℝ) (hδ : 0 < δ) :
    0 ≤ pairCost ψ N s t δ d := by
  unfold pairCost defectPrice base cost
  positivity

theorem component_sum (h : State .hard N ψ) {M : Family L (Knot δ d) (Knot δ d)}
    (hm : Free M) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (hσ : σ^2 = 1) (hs : 0 < s) (hL : 1 ≤ s * L) (hn : (N : ℝ) ≤ s * volume L)
    (hst : s ≤ t) (ht' : 100*(3*t) ≤ δ^7) :
    tracePair ψ M (focus L σ δ d t) (focus L σ δ d t) ≤
      (2/d)^2 * pairCost ψ N s t δ d := by
  have hh (i j : Knot δ d) :=
    (abs_le.mp (window_response h (hm.solo i j) hδ hδ' hd hd' hσ (centers i)
      (centers j) hs hL hn hst ht')).2
  unfold tracePair
  refine (sum_le_sum (fun i _ => sum_le_sum fun j _ => hh i j)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,sum_const,card_univ,nsmul_eq_mul,←mul_assoc,←sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (knot_count _ hd hd') 2)
    (pairCost_nonneg _ _ _ _ _ _ hδ)

theorem grid_expand (h : State .hard N ψ) (σ δ d : ℝ) (hd : 0 < d)
    (hs : 0 < s) (hL : 1 ≤ s * L) (hn : (N : ℝ) ≤ s * volume L)
    (hst : s ≤ t) {b : ℝ} (hb : 0 < b) (hf : ∀ x, RowBound (packets (focus L σ δ d s) x) b) :
    let M := sample (focus L σ δ d s) hb
    tracePair ψ M (focus L σ δ d s) (focus L σ δ d s) ≤
      tracePair ψ M (focus L σ δ d t) (focus L σ δ d t) + 180*cost ψ s := by
  intro M
  let p : Knot δ d → Site L → ℝ := grid σ
  have ho : Overlap p 5 := grid_overlap σ δ hd
  have hp := model_price h (free_sample _ hb hf) ho ho (by norm_num) (shell L t)
  have he := hp.telescope (sample_sym ψ _ p hb) (by norm_num) hs hL hn hst (subset_refl _)
  rw [level,level,model_rect,model_rect] at he
  change tracePair ψ M (fun i => cut (shell L s) (p i)) (fun i => cut (shell L s) (p i)) ≤
    tracePair ψ M (fun i => cut (shell L t) (p i)) (fun i => cut (shell L t) (p i)) + _
  dsimp only [M]
  linarith only [(abs_le.mp he).1]

def zoneCost (ψ : Wave (Site L)) (N : ℕ) (s t δ d : ℝ) :=
  8*(2/d)^2 * pairCost ψ N s t δ d + 1440*cost ψ s + 7680*√d*s*volume L

theorem zone_bound (h : State .hard N ψ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hd : 0 < d) (hd' : 3*d ≤ δ) (hσ : σ^2 = 1)
    (hs : 0 < s) (hsd : s ≤ d) (hL : 1 ≤ s * L) (hn : (N : ℝ) ≤ s * volume L)
    (hst : s ≤ t) (ht' : 100*(3*t) ≤ δ^7) :
    occ ψ (zone L σ δ s) ≤ zoneCost ψ N s t δ d := by
  have hh : s ≤ 1/4 := by
    linarith only [hδ',(small_errors hδ hδ' (by linarith : 0 ≤ 3*t) ht').1,hst]
  have hd₁ : d ≤ 1 := by linarith
  have hb : 0 < 240*√d*s := by positivity
  have hf := grid_rows σ δ hd hd₁ hs hh hsd hL
  have he := component_sum h (free_sample _ hb hf) hδ hδ' hd hd₁ hσ hs hL hn hst ht'
  have hx := grid_expand h σ δ d hd hs hL hn hst hb hf
  dsimp only at hx
  have hy := sample_bound _ hb hf h.unit
  unfold zoneCost
  linarith only [grid_mass ψ σ s hd hd',he,hx,hy]

def edges (L : ℕ) [NeZero L] (δ r : ℝ) :=
  patch L 0 δ r ∪ patch L 1 δ r

variable {r : ℝ}

theorem edges_subset (L : ℕ) [NeZero L] (δ r : ℝ) : edges L δ r ⊆ shell L r :=
  union_subset (filter_subset ..) (filter_subset ..)

theorem edges_card (hδ' : δ ≤ 1) (hr : 0 < r) (hr' : r ≤ 1/4)
    (hrδ : r ≤ δ) (hL : 1 ≤ r * L) :
    ((edges L δ r).card:ℝ) ≤ 96*√δ*r*volume L := by
  unfold edges
  refine (Nat.cast_le.mpr (card_union_le ..)).trans ?_
  rw [Nat.cast_add]
  linarith only [patch_size 0 hr hr' hrδ hδ' hL,patch_size 1 hr hr' hrδ hδ' hL]

theorem away (hr : 0 < r) (hrs : r ≤ s) (hrδ : r ≤ δ) :
    (shell L r \ edges L δ r) ⊆ zone L 1 δ s ∪ zone L (-1) δ s := by
  intro k hk
  obtain ⟨hk,he⟩ := mem_sdiff.mp hk
  have hs := shell_mono L hrs hk
  have hl : 2*δ ≤ c k.1 := by
    by_contra! hh
    apply he
    refine mem_union_left _ (mem_filter.mpr ⟨hk,?_⟩)
    have hg : Thin r k := mem_shell.mp hk
    rw [abs_le]
    constructor <;> linarith only [hh,hrδ,hr,(abs_le.mp hg.equation).1,(abs_le.mp (c_range k.2)).2]
  have hu : c k.1 ≤ 1-2*δ := by
    by_contra! hh
    apply he
    refine mem_union_right _ (mem_filter.mpr ⟨hk,?_⟩)
    rw [abs_le]
    constructor <;> linarith only [hh,hrδ,hr,(abs_le.mp (c_range k.1)).2]
  have hn : Chords.s k.1 ≠ 0 := by
    intro hn
    have hh := cs k.1
    rw [hn] at hh
    nlinarith
  rcases lt_or_gt_of_ne hn with h|h
  · exact mem_union_right _ (mem_filter.mpr ⟨hs,hl,hu,by simpa using h⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hs,hl,hu,by simpa using h⟩)

theorem occ_union (ψ : Wave (Site L)) (S T : Finset (Site L)) :
    occ ψ (S ∪ T) ≤ occ ψ S + occ ψ T := by
  unfold occ
  rw [←sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem outside_edges (h : State .hard N ψ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hd : 0 < d) (hd' : 3*d ≤ δ)
    (hr : 0 < r) (hrs : r ≤ s) (hsd : s ≤ d) (hL : 1 ≤ r * L)
    (hn : (N : ℝ) ≤ r * volume L) (hst : s ≤ t) (ht' : 100*(3*t) ≤ δ^7) :
    occ ψ (shell L r \ edges L δ r) ≤ 2 * zoneCost ψ N s t δ d := by
  have he (σ : ℝ) (hσ : σ^2 = 1) := zone_bound h hδ hδ' hd hd' hσ (hr.trans_le hrs) hsd
    (hL.trans (mul_le_mul_of_nonneg_right hrs (Nat.cast_nonneg L)))
    (hn.trans (mul_le_mul_of_nonneg_right hrs (volume_pos _).le)) hst ht'
  refine (occ_mono ψ (away hr hrs (by linarith : r ≤ δ))).trans
    ((occ_union ..).trans ?_)
  rw [two_mul]
  exact add_le_add (he 1 (by norm_num)) (he (-1) (by norm_num))

end Spectral
end Moat
