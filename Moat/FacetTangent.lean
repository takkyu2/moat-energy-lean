module

public import Moat.FacetRegion

/-! # A single tangent approximates every point of the angular region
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

theorem velocity (f : Scales σ d p b)
    (hk : k ∈ region L σ p b w) (hl : l ∈ region L σ p b w) :
    |s k.1 - s l.1| ≤ 1000*p ∧ |s k.2 - s l.2| ≤ 40*p := by
  obtain ⟨hk,ha,hc,hk'⟩ := mem_filter.mp hk
  obtain ⟨hl,hb,hd,hl'⟩ := mem_filter.mp hl
  have hs : |s k.2-s l.2| ≤ 40*p :=
    (abs_sub_le _ w _).trans (by linarith only [hk',hl',abs_sub_comm (s l.2) w])
  have ht := Prism.chart (by linarith : 1/4 ≤ c k.2+c l.2) hs
  have hu : |c k.1-c l.1| ≤ 322*p := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ht,abs_le.mp (Thin.equation (mem_shell.mp hk)),
      abs_le.mp (Thin.equation (mem_shell.mp hl)),f.bp]
  have hx : 1 ≤ |s k.1+s l.1| := by
    have he : |σ| = 1 := by simpa [f.hσ] using (sqrt_sq_eq_abs σ).symm
    have hh := le_abs_self (σ*(s k.1+s l.1))
    rw [abs_mul,he,one_mul,mul_add] at hh
    linarith only [hh,ha,hb]
  refine ⟨?_,hs⟩
  have he : |s k.1-s l.1| * |s k.1+s l.1| = |c k.1-c l.1| * |c k.1+c l.1| := by
    rw [←abs_mul,←abs_mul,show (s k.1-s l.1)*(s k.1+s l.1) =
      -((c k.1-c l.1)*(c k.1+c l.1)) by linarith only [cs k.1,cs l.1],abs_neg]
  have hp := f.hp
  linarith only [mul_le_mul_of_nonneg_left hx (abs_nonneg (s k.1-s l.1)),he,
    mul_le_mul hu ((abs_add_le ..).trans (add_le_add (c_range k.1) (c_range l.1)))
      (abs_nonneg _) (by positivity),hp]

theorem tangent (L : ℕ) [NeZero L] (f : Scales σ d p b) (w : ℝ) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 4 ∧ ∀ k ∈ region L σ p b w, Slant.Aligned u p k := by
  by_cases h : (region L σ p b w).Nonempty
  · obtain ⟨l,hl⟩ := h
    have hl' : 1/2 ≤ |s l.1| := by
      have he : |σ| = 1 := by simpa [f.hσ] using (sqrt_sq_eq_abs σ).symm
      have hh := (mem_filter.mp hl).2.1.trans (le_abs_self _)
      rwa [abs_mul,he,one_mul] at hh
    let β := s l.2/s l.1
    have hv : 0 < |s l.1| := by linarith
    have hh : |β| ≤ 2 := by
      rw [show β = s l.2/s l.1 from rfl,abs_div,div_le_iff₀ hv]
      linarith [s_range l.2]
    have he : β*s l.1 = s l.2 := div_mul_cancel₀ _ (abs_pos.mp hv)
    refine ⟨2+β,by linarith [abs_le.mp hh],by linarith [abs_le.mp hh],fun k hk => ?_⟩
    obtain ⟨h₁,h₂⟩ := velocity f hk hl
    have hm := mul_le_mul hh h₁ (abs_nonneg _) (by norm_num)
    rw [←abs_mul] at hm
    rw [Slant.Aligned,abs_le]
    constructor <;> linarith only [he,abs_le.mp h₂,abs_le.mp hm,f.hp]
  exact ⟨0,le_rfl,by norm_num,fun k hk => False.elim (h ⟨k,hk⟩)⟩

end Facet
end Moat
