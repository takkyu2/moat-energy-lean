module

public import Moat.FacetRegion

/-! # A nearby extension recovers the oriented sine chart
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

theorem recover (f : Scales σ d p b) (hw : |w| ≤ 9/10+p)
    (h₁ : Good d u) (h₂ : Good d v) (hu : |u-w| ≤ 2*p) (hv : |v-w| ≤ 2*p)
    (hk : Thin b k) (hl : Thin (32*b) l) (hx : Thin (32*b) k') (hy : Thin (32*b) l')
    (hp : k'+l'=k+l) (he : pattern σ d u v k' l' ≠ 0) :
    k ∈ region L σ p b w := by
  have hs : 100000*(32*b) < d*span d u v := by
    linarith only [f.hb,f.small,mul_le_mul_of_nonneg_left
      (span_bounds f.hd f.hd' h₁ h₂).1 f.hd.le]
  obtain ⟨ha,_,hm,hh⟩ := fix_estimate f.hσ f.hd f.hd' h₁ h₂
    (by linarith [f.hb] : 0 ≤ 32*b) hs hx hy (hk.trans (by linarith [f.hb])) hl hp he
  obtain ⟨_,hc,hd⟩ := source f hu hv he
  have h₀ : |half k'.2 l'.2| ≤ 4*p := by
    rw [half,abs_le];constructor <;>linarith [abs_le.mp hc,abs_le.mp hd]
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
  rw [sq_abs] at h₃
  have h₄ : |half k.2 l.2| ≤ 5*p := by
    have hp := f.hp
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [h₃,(abs_le.mp hh).1,f.bd,f.hdp,f.hb]
  refine situated f hw hk ha ?_
  unfold mid at hm
  unfold half at h₄
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₄,abs_le.mp hm,abs_le.mp hc,
    abs_le.mp hd,f.bd,f.dp,f.hb]

theorem lifted (f : Scales σ d p b) (hw : |w| ≤ 9/10+p)
    (h₁ : Good d u) (h₂ : Good d v) (hu : |u-w| ≤ 2*p) (hv : |v-w| ≤ 2*p)
    (hk : Thin b k) (hq : Thin b q)
    (hg : gap (k+q) P ≤ 4*b)
    (he : Chords.extend (rate d u v) (pattern σ d u v) P ≠ 0) :
    k ∈ region L σ p b w := by
  have hh := (pattern_compatible f.hσ f.hd f.hd' h₁ h₂).support (rate_pos f.hd u v).le P
  have hx : pattern σ d u v (best P).1 (best P).2 ≠ 0 :=
    (lt_of_lt_of_le (lt_of_le_of_ne hh.1 (Ne.symm he)) hh.2).ne'
  have hm : distanceTo P (best P) ≤ 6*b := by
    refine (best_le P (k,q)).trans ?_
    change height k+height q+gap P (k+q) ≤ _
    rw [gap_comm]
    linarith only [show height k ≤ b from hk,show height q ≤ b from hq,hg]
  let l := (best P).1 + (best P).2 + -k
  have hl : gap l q ≤ 2*gap (k+q) ((best P).1+(best P).2) := by
    rw [gap_comm (k+q)]
    simpa only [add_right_comm k q (-k),add_neg_cancel,zero_add] using
      gap_shift ((best P).1+(best P).2) (k+q) (-k)
  unfold distanceTo radius at hm
  have h₃ := height_nonneg (best P).1
  have h₄ := height_nonneg (best P).2
  have h₅ := gap_nonneg P ((best P).1+(best P).2)
  refine recover f hw h₁ h₂ hu hv hk (l:=l) ?_ ?_ ?_ (by unfold l;abel) hx
  · refine (change_g l q).trans ?_
    linarith only [show height q ≤ b from hq,hl,gap_tri (k+q) P ((best P).1+(best P).2),
      hm,hg,h₃,h₄,f.hb]
  · change height _ ≤ _
    linarith only [hm,h₄,h₅,f.hb]
  change height _ ≤ _
  linarith only [hm,h₃,h₅,f.hb]

end Facet
end Moat
