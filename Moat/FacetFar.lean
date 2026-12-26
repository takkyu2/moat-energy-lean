module

public import Moat.FacetTiers

/-! # First-order extension errors on pairs of separated detector windows
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Facet

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {M : Family L (CenterIndex d) (CenterIndex d)}
variable {w : ℝ} {i j : CenterIndex d} {k' l' : Site L}

theorem selected_error (F G : CenterIndex d → CenterIndex d → ℝ)
    (hf : ∑ i, ∑ j, hit (F i j) ≤ 50) (hg : ∑ i, ∑ j, hit (G i j) ≤ 50)
    (ht : 0 ≤ t) (hh : ∀ i j, far p i j → |F i j-G i j| ≤ t) :
    ∑ i, ∑ j, |if far p i j then F i j-G i j else 0| ≤ 100*t := by
  have he (i j : CenterIndex d) :
      |if far p i j then F i j-G i j else 0| ≤ (hit (F i j)+hit (G i j))*t := by
    split
    next h => exact pay_hit (hh i j h)
    rw [abs_zero]
    exact mul_nonneg (add_nonneg (hit_pos _) (hit_pos _)) ht
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => he i j).trans ?_
  simp only [←sum_mul,sum_add_distrib]
  exact mul_le_mul_of_nonneg_right (by linarith only [hf,hg]) ht

theorem slope (hd : 0 < d) (hp : 0 < p) (h : far p i j) :
    Side.rate d (point i) (point j) ≤ 2000000/(d*p) := by
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact mul_le_mul_of_nonneg_left (h.le.trans (le_add_of_nonneg_left hd.le)) hd.le

theorem pair_error (f : Scales σ d p b) (ht : 0 < t)
    (hk : Thin (3*t) k) (hl : Thin t l) :
    ∑ i, ∑ j, |clip (far p) (formMask L σ d - liftedMask L σ d) i j k l| ≤
      10^10*t/(d*p) := by
  have hp := f.hp
  have hd := f.hd
  have hr : radius k l ≤ 4*t :=
    (add_le_add (show height k ≤ 3*t from hk) (show height l ≤ t from hl)).trans_eq (by ring)
  have hh := selected_error (p:=p) (fun i j => formMask L σ d i j k l)
    (fun i j => liftedMask L σ d i j k l) (count_form σ hd ..) (count_lifted hd f.hd' f.hσ ..)
    (by positivity : 0 ≤ 2*(2000000/(d*p))*(4*t))
    (fun i j h => ((pattern_compatible f.hσ hd f.hd' (good i) (good j)).error
      (rate_pos hd _ _).le k l).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (slope hd hp h) (by norm_num)) hr
          (radius_nonneg ..) (by positivity)))
  simp only [clip,ite_apply,Pi.sub_apply,Pi.zero_apply]
  refine hh.trans ?_
  field_simp
  norm_num

theorem translation (f : Scales σ d p b) (hr : 0 < r) (k l : Site L)
    {z : Site L} (hz : Tiny (4*r) z) :
    ∑ i, ∑ j, |clip (far p) (liftedMask L σ d) i j k l
      - clip (far p) (liftedMask L σ d) i j (k+z) l| ≤ 10^10*r/(d*p) := by
  have hp := f.hp
  have hd := f.hd
  have hg : gap (k+l) (k+z+l) ≤ 16*r := by
    rw [add_right_comm k z l,gap_comm]
    exact (gap_tiny _ hz).trans_eq (by ring)
  have hh := selected_error (p:=p) (fun i j => liftedMask L σ d i j k l)
    (fun i j => liftedMask L σ d i j (k+z) l)
    (count_lifted hd f.hd' f.hσ ..) (count_lifted hd f.hd' f.hσ ..)
    (by positivity : 0 ≤ 2*(2000000/(d*p))*(16*r))
    (fun i j h => (extend_lip (rate_pos hd _ _).le _ _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (slope hd hp h) (by norm_num)) hg
        (gap_nonneg ..) (by positivity)))
  refine le_trans ?_ (hh.trans (show 100*(2*(2000000/(d*p))*(16*r)) ≤ 10^10*r/(d*p)
    by field_simp;norm_num))
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases hn : far p i j <;> simp [clip,hn]

end Facet
end Moat
