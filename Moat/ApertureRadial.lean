module

public import Moat.ApertureCorners

/-! # Pay the angular area whichever leg has high radial energy
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Aperture
open Moat.Chords Moat.Side Moat.Across Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q z : Site L} {Z Y : Finset (Site L)} {d t r u v : ℝ}

open Moat.Record
variable {N : ℕ} {ψ : Wave (Site L)} {T : Tag L} {f g : Site L → ℝ}

def toll (ψ : Wave (Site L)) (N : ℕ) (d r : ℝ) :=
  √d*cost ψ r + √(kinetic ψ*N)/r

theorem toll_pos (ψ : Wave (Site L)) (N : ℕ) (d : ℝ) (hr : 0 < r) :
    0 ≤ toll ψ N d r := by unfold toll cost;positivity

theorem pay_toll (hm : Spectral.mass ψ f ≤ kinetic ψ/r^2)
    (hd : 0 < d) (hr : 0 < r) :
    2*√((221184*d*r*volume L + 1024*N)*Spectral.mass ψ f) ≤ 1000*toll ψ N d r := by
  have hv := volume_pos L
  have hh := kinetic_nonneg ψ
  have h₁ := toll_pos ψ N d hr
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,sq_sqrt (mul_nonneg (by positivity) (mass_nonneg ..)),mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
    (by positivity)) (by norm_num : (0:ℝ) ≤ 2^2)).trans ?_
  rw [toll,add_sq]
  have ht : 0 ≤ 2*(√d*cost ψ r)*(√(kinetic ψ*N)/r) := by unfold cost; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (le_add_of_nonneg_right ht) le_rfl)
    (by norm_num : (0:ℝ) ≤ 1000^2))
  rw [cost,mul_pow,sq_sqrt hd.le,sq_sqrt (by positivity),div_pow,sq_sqrt (by positivity)]
  field_simp
  linarith only [show 0 ≤ d*r*volume L*kinetic ψ by positivity,
    show 0 ≤ kinetic ψ*N by positivity]

theorem inner_loss (ψ : Wave (Site L)) (d : ℝ) (hr : 0 < r) (hrt : r ≤ t) :
    Spectral.mass ψ (innerCut L d t - innerCut L d r) ≤ kinetic ψ / r^2 := by
  refine le_trans ?_ (occ_tail ψ hr (S:=univ \ shell L r) (fun _ h => (mem_sdiff.mp h).2))
  have hz (k : Site L) (hk : k ∈ shell L r) : (innerCut L d t - innerCut L d r) k = 0 := by
    simp [innerCut,cut,hk,shell_mono L hrt hk]
  unfold Spectral.mass Spectral.occ
  rw [←sum_subset (subset_univ (univ \ shell L r)) (by
    intro k hk he
    have hh : k ∈ shell L r := by_contra fun hn => he (mem_sdiff.mpr ⟨hk,hn⟩)
    rw [hz k hh];norm_num)]
  refine sum_le_sum fun k hk => mul_le_of_le_one_left (sq_nonneg _) ?_
  have he : innerCut L d r k = 0 := by simp [innerCut,cut,(mem_sdiff.mp hk).2]
  rw [Pi.sub_apply,he,sub_zero]
  exact (pow_le_pow_left₀ ((inner_unit L d t) k).1 ((inner_unit L d t) k).2 2).trans_eq (one_pow _)

theorem high_inner (hψ : State .hard N ψ) (hs : Solo T) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hr : 0 < r) (hrt : r ≤ t) (htr : t ≤ 4*r) (htd : t ≤ d) (hl : 1 ≤ r*L) :
    |P ψ T (innerCut L d t-innerCut L d r) (outerCut L d t)| ≤ 1000*toll ψ N d r := by
  have hv := volume_pos L
  have hh (k : Site L) (hk : (innerCut L d t-innerCut L d r) k ≠ 0) :
      Thin t k ∧ |s k.2| ≤ 2*d := by
    constructor
    · by_contra he
      have he' : k ∉ shell L t := fun he' => he (mem_shell.mp he')
      have hn : k ∉ shell L r := fun h => he' (shell_mono L hrt h)
      simp [innerCut,cut,he',hn] at hk
    by_contra! he
    have hn : near d k = 0 := shade_off hd he.le
    simp [innerCut,cut,hn] at hk
  have hg (q : Site L) (he : outerCut L d t q ≠ 0) : q ∈ shell L t := by
    by_contra hn
    simp [outerCut,cut,hn] at he
  refine (corners hψ.unit hs hh (outer_unit L d t) hg (hr.trans_le hrt) htd hd'
    (hl.trans (mul_le_mul_of_nonneg_right hrt (Nat.cast_nonneg L)))).trans ?_
  refine le_trans ?_ (pay_toll (N:=N) (inner_loss ψ d hr hrt) hd hr)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg ..)
  linarith only [(outer_unit L d t).mass_le hψ,mul_le_mul_of_nonneg_right htr
    (show 0 ≤ d*volume L by positivity)]

theorem high_outer (hψ : State .hard N ψ) (hs : Solo T) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hr : 0 < r) (hrt : r ≤ t) (htd : t ≤ d) (hl : 1 ≤ r*L) :
    |P ψ T (outerCut L d t-outerCut L d r) (innerCut L d r)| ≤ 1000*toll ψ N d r := by
  have hv := volume_pos L
  refine (P_bound hψ.unit hs _ _).trans ?_
  refine le_trans ?_ (pay_toll (N:=N) (outer_loss ψ d t hr hrt) hd hr)
  refine le_trans ?_ (le_mul_of_one_le_left (sqrt_nonneg _) (by norm_num : (1:ℝ) ≤ 2))
  apply sqrt_le_sqrt
  rw [mul_comm (Spectral.mass ψ _)]
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg ..)
  linarith only [(inner_unit L d r).mass_le hψ,inner_area hd hd' hr (hrt.trans htd) hl,
    Nat.cast_nonneg (α:=ℝ) N,show 0 < d*r*volume L by positivity]

def test (ψ : Wave (Site L)) (T : Tag L) (d r : ℝ) :=
  P ψ T (innerCut L d r) (outerCut L d r)

theorem step (hψ : State .hard N ψ) (hs : Solo T) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hr : 0 < r) (hrt : r ≤ t) (htr : t ≤ 4*r) (htd : t ≤ d) (hl : 1 ≤ r*L) :
    |test ψ T d t - test ψ T d r| ≤ 2000*toll ψ N d r := by
  have hi := high_inner hψ hs hd hd' hr hrt htr htd hl
  have ho := high_outer hψ hs hd hd' hr hrt htd hl
  rw [P_sub] at hi ho
  rw [P_swap ψ T (outerCut L d t),P_swap ψ T (outerCut L d r)] at ho
  refine (abs_sub_le _ (P ψ T (innerCut L d r) (outerCut L d t)) _).trans ?_
  exact (add_le_add hi ho).trans_eq (by ring)

end Aperture
end Moat
