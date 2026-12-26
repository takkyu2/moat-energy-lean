module

public import Moat.FacetKeep
public import Moat.FacetTangent

/-! # The restricted detector has both legs in one angular region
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

variable {g : ℕ}

theorem leg (f : Scales σ d p b) (hk : Thin b k) (hq : Thin b q)
    (hz : ∀ z ∈ Z, ∀ l, gap (l+z) l ≤ 4*b)
    (he : Side.residual ψ (keep M (near p g)) σ Z k q ≠ 0) :
    k ∈ part L σ p b g := by
  obtain ⟨i,j,h,h₀⟩ := live he
  obtain ⟨hw,hu,hv⟩ := place f.hp h
  rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply] at h₀
  by_cases ha : formMask L σ d i j k q ≠ 0
  · obtain ⟨hs,hx,_⟩ := source f hu hv ha
    exact situated f hw hk hs (by linarith [f.hp])
  rw [not_ne_iff.mp ha,zero_sub,neg_ne_zero,smear_value] at h₀
  obtain ⟨z,hz',hy⟩ := exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.mp h₀).1
  refine lifted f hw (good i) (good j) hu hv hk hq ?_ hy
  rw [gap_comm,add_right_comm]
  exact hz z hz' _

theorem trim (f : Scales σ d p b) (hs : S ⊆ shell L b) (ht : T ⊆ shell L b)
    (hz : ∀ z ∈ Z, ∀ l, gap (l+z) l ≤ 4*b) (ψ : Wave (Site L))
    (M : Family L (CenterIndex d) (CenterIndex d)) (g : ℕ) :
    rect (Side.residual ψ (keep M (near p g)) σ Z) S T =
      rect (Side.residual ψ (keep M (near p g)) σ Z)
        (S ∩ part L σ p b g) (T ∩ part L σ p b g) := by
  let K := Side.residual ψ (keep M (near p g)) σ Z
  have hh (k q : Site L) (hk : k ∈ S) (hq : q ∈ T) (he : K k q ≠ 0) :
      k ∈ part L σ p b g ∧ q ∈ part L σ p b g := by
    have ha := mem_shell.mp (hs hk)
    have hb := mem_shell.mp (ht hq)
    exact ⟨leg f ha hb hz he,leg f hb ha hz
      (by rw [residual_sym ψ (keep M (near p g)) σ Z q k]; exact he)⟩
  unfold rect
  symm
  refine Eq.trans ?_ (sum_subset inter_subset_left (s₁:=S ∩ part L σ p b g) ?_)
  · exact sum_congr rfl fun k hk => sum_subset inter_subset_left fun q hq hn =>
      by_contra fun he => hn (mem_inter.mpr ⟨hq,(hh k q (mem_inter.mp hk).1 hq he).2⟩)
  exact fun k hk hn => sum_eq_zero fun q hq => by_contra fun he =>
    hn (mem_inter.mpr ⟨hk,(hh k q hk hq he).1⟩)

end Facet
end Moat
