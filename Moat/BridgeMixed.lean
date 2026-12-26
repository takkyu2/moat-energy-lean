module

public import Moat.SeamBound

/-! # Separate angular scales for the radial change of a mixed pair
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Bridge
open Moat.Seam
open Moat.Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l : Site L} {d r t h u v x y z : ℝ}


open Moat.Spectral Moat.Dual Moat.Cloud Moat.Record
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion}
    {Z Y : Finset (Site L)} {T U : Tag L}
    {a b : ℝ} {f m : Site L → ℝ}

variable {δ : ℝ}

variable {w D : ℝ}

theorem high_inner (hψ : State .hard N ψ) (hs : Solo T) (D : ℝ) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hr : 0 < r) (hrt : r ≤ t) (htr : t ≤ 4*r) (htd : t ≤ d) (hl : 1 ≤ r*L) :
    |P ψ T (innerCut L d t-innerCut L d r) (outerCut L D t)| ≤ 1000*toll ψ N d r := by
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
  have hg (q : Site L) (he : outerCut L D t q ≠ 0) : q ∈ shell L t := by
    by_contra hn
    simp [outerCut,cut,hn] at he
  refine (corners hψ.unit hs hh (outer_unit L D t) hg (hr.trans_le hrt) htd hd'
    (hl.trans (mul_le_mul_of_nonneg_right hrt (Nat.cast_nonneg L)))).trans ?_
  refine le_trans ?_ (pay_toll (N:=N) (inner_loss ψ d hr hrt) hd hr)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg ..)
  linarith only [(outer_unit L D t).mass_le hψ,mul_le_mul_of_nonneg_right htr
    (show 0 ≤ d*volume L by positivity)]

theorem high_outer (hψ : State .hard N ψ) (hs : Solo T) (D : ℝ) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hr : 0 < r) (hrt : r ≤ t) (htd : t ≤ d) (hl : 1 ≤ r*L) :
    |P ψ T (outerCut L D t-outerCut L D r) (innerCut L d r)| ≤ 1000*toll ψ N d r := by
  have hv := volume_pos L
  refine (P_bound hψ.unit hs _ _).trans ?_
  refine le_trans ?_ (pay_toll (N:=N) (outer_loss ψ D t hr hrt) hd hr)
  refine le_trans ?_ (le_mul_of_one_le_left (sqrt_nonneg _) (by norm_num : (1:ℝ) ≤ 2))
  apply sqrt_le_sqrt
  rw [mul_comm (Spectral.mass ψ _)]
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg ..)
  linarith only [(inner_unit L d r).mass_le hψ,inner_area hd hd' hr (hrt.trans htd) hl,
    Nat.cast_nonneg (α:=ℝ) N,show 0 < d*r*volume L by positivity]

def mixed (ψ : Wave (Site L)) (T : Tag L) (d D r : ℝ) :=
  P ψ T (innerCut L d r) (outerCut L D r)

theorem step (hψ : State .hard N ψ) (hs : Solo T) (D : ℝ) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hr : 0 < r) (hrt : r ≤ t) (htr : t ≤ 4*r) (htd : t ≤ d) (hl : 1 ≤ r*L) :
    |mixed ψ T d D t - mixed ψ T d D r| ≤ 2000*toll ψ N d r := by
  have hi := high_inner hψ hs D hd hd' hr hrt htr htd hl
  have ho := high_outer hψ hs D hd hd' hr hrt htd hl
  rw [P_sub] at hi ho
  rw [P_swap ψ T (outerCut L D t),P_swap ψ T (outerCut L D r)] at ho
  refine (abs_sub_le _ (P ψ T (innerCut L d r) (outerCut L D t)) _).trans ?_
  exact (add_le_add hi ho).trans_eq (by ring)

theorem variation (hψ : State .hard N ψ) (hs : Solo T) (D : ℝ) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hr : 0 < r) (hrt : r ≤ t) (htd : t ≤ d) (hl : 1 ≤ r*L) :
    |mixed ψ T d D t - mixed ψ T d D r| ≤ 4000*toll ψ N d r := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (t/r) (by norm_num : (1:ℝ) < 4)
  rw [div_lt_iff₀ hr] at hj
  induction j generalizing r with
  | zero =>
    rw [pow_zero,one_mul] at hj
    exact False.elim (not_lt_of_ge hrt hj)
  | succ j ih =>
    rcases le_total t (4*r) with ht|ht
    · exact (step hψ hs D hd hd' hr hrt ht htd hl).trans (by linarith only [toll_pos ψ N d hr])
    rw [pow_succ,mul_assoc] at hj
    have he := ih (by positivity : 0 < 4*r) ht (by linarith) hj
    have hh := step hψ hs D hd hd' hr (by linarith : r ≤ 4*r) le_rfl (ht.trans htd) hl
    refine (abs_sub_le _ (mixed ψ T d D (4*r)) _).trans ?_
    linarith only [he,hh,toll_step ψ N d hr]

end Bridge
end Moat
