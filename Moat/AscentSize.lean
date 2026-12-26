module

public import Moat.AscentRange

/-! # Size and contact errors for the broad correction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Ascent
open Contour
variable {R B : ℕ} {x z r K β τ δ M C I κ c χ d : ℝ}

open Scatter

def tone (κ x : ℝ) := κ*x^2
def size (x z : ℝ) := x^3*z^2
def residue (x z : ℝ) := x^5/z^2
def motion (χ x z : ℝ) := χ*x^5/z

def pairCoef (κ δ I : ℝ) := κ^4*ceiling δ/I
def tripleCoef (κ δ I c : ℝ) := 288*(κ^2*pairCoef κ δ I+c*κ^6)

theorem norm_calc (s : Zone x z) (κ δ I : ℝ) :
    normBound δ (width x z) I (tone κ x) = pairCoef κ δ I*x^6*z^2 := by
  have hx := s.pos
  have hz := s.zpos
  unfold normBound tone width pairCoef
  field_simp

theorem volume_calc (s : Zone x z) (κ δ I c : ℝ) (hc : 0 < c) :
    volumeBound δ (inner x z) (width x z) I (c/broad x z) (tone κ x) ≤
      tripleCoef κ δ I c * x^6/z^42 := by
  have hx := s.pos
  have hz := s.zpos
  rw [volumeBound, norm_calc s]
  calc
    _ = 288*(κ^2*pairCoef κ δ I+c*κ^6/z^12)*x^6/z^42 := by
      unfold Weave.sizeBound tone inner broad
      field_simp
      ring
    _ ≤ _ := by
      have h : c*κ^6/z^12 ≤ c*κ^6 :=
        div_le_self (by positivity) (one_le_pow₀ s.one)
      unfold tripleCoef
      gcongr

theorem pair_pos (hk : 0 < κ) (hd : 0 < δ) (hi : 0 < I) : 0 < pairCoef κ δ I := by
  have := ceiling_pos hd
  unfold pairCoef
  positivity

theorem triple_pos (hk : 0 < κ) (hd : 0 < δ) (hi : 0 < I) (hc : 0 < c) :
    0 < tripleCoef κ δ I c := by
  have := pair_pos hk hd hi
  unfold tripleCoef
  positivity

theorem size_le (hk : 0 < κ) (hd : 0 < δ) (hi : 0 < I) (hc : 0 < c) :
    ∀ᶠ z : ℝ in atTop, ∀ {x}, Zone x z →
    localBound δ (inner x z) (width x z) I (c/broad x z) (tone κ x) ≤ (size x z)^2 := by
  have hf := pair_pos hk hd hi
  have hg := triple_pos hk hd hi hc
  filter_upwards [eventually_ge_atTop (pairCoef κ δ I + tripleCoef κ δ I c)] with z ha
  intro x s
  have hx := s.pos
  have hz := s.zpos
  rw [localBound,norm_calc s]
  calc
    _ ≤ pairCoef κ δ I*x^6*z^2 + tripleCoef κ δ I c*x^6/z^42 / 2 := by
      gcongr
      exact volume_calc s κ δ I c hc
    _ = (pairCoef κ δ I + tripleCoef κ δ I c / (2*z^44))*(x^6*z^2) := by field_simp
    _ ≤ z^2*(x^6*z^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h : 1 ≤ 2*z^44 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ s.one)
      exact ((add_le_add le_rfl (div_le_self hg.le h)).trans ha).trans
        ((pow_one z).symm.le.trans (pow_le_pow_right₀ s.one (by decide)))
    _ = _ := by unfold size; ring

theorem residue_le (hk : 0 < κ) (hd : 0 < δ) (hi : 0 < I) (hc : 0 < c) :
    ∀ᶠ z : ℝ in atTop, ∀ {x}, Zone x z →
    pairBound δ (inner x z) (width x z) I (c/broad x z) (tone κ x) ≤ (residue x z)^2 := by
  have hg := triple_pos hk hd hi hc
  filter_upwards [eventually_ge_atTop (24*c*κ^6+2*κ^2*tripleCoef κ δ I c)] with z ha
  intro x s
  have hx := s.pos
  have hz := s.zpos
  rw [pairBound]
  calc
    _ ≤ 24*(c/broad x z)*(tone κ x)^6 +
        2*(tone κ x)^2*(tripleCoef κ δ I c*x^6/z^42) := by
      gcongr
      exact volume_calc s κ δ I c hc
    _ = (24*c*κ^6+2*κ^2*tripleCoef κ δ I c/z^32)*(x^10/z^10) := by
      unfold tone broad
      field_simp
    _ ≤ z^6*(x^10/z^10) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h : 1 ≤ z^32 := one_le_pow₀ s.one
      exact ((add_le_add le_rfl (div_le_self (by positivity) h)).trans ha).trans
        ((pow_one z).symm.le.trans (pow_le_pow_right₀ s.one (by decide)))
    _ = _ := by unfold residue; field_simp

end Ascent
end Moat
