module

public import Moat.SpiralFinite
public import Moat.OctaveScales

/-! # A logarithmic aspect ratio for the angular and normal widths
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spiral
set_option exponentiation.threshold 3000
open Moat.Dual Moat.Spectral Moat.Aperture Moat.Side Moat.Seam Moat.Across
open Moat.Opposite Moat.Screen

variable {L N j n : ℕ} [NeZero L] {ψ : Wave (Site L)} {x y d w t : ℝ}


structure Link (x y : ℝ) : Prop where
  pos : 0 < x
  small : x ≤ 1/10^1200
  one : 1 ≤ y
  value : y^4 = 100*ell (x^8)

theorem Link.tiny (h : Link x y) : Octave.Tiny x := ⟨h.pos,h.small.trans (by norm_num)⟩

theorem link (hx : 0 < x) (hs : x ≤ 1/10^1200) : ∃ y, Link x y := by
  have e : Octave.Tiny x := ⟨hx,hs.trans (by norm_num)⟩
  have hp : 1 ≤ 100*ell (x^8) := by linarith only [(Octave.ell_bounds e).1]
  have hq : 1 ≤ √(100*ell (x^8)) := sqrt_one.symm.le.trans (sqrt_le_sqrt hp)
  refine ⟨_,hx,hs,sqrt_one.symm.le.trans (sqrt_le_sqrt hq),?_⟩
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt (zero_le_one.trans hp)]

theorem Link.ypos (h : Link x y) : 0 < y := zero_lt_one.trans_le h.one

theorem Link.budget (h : Link x y) : x^2*y^12 ≤ 1/10^550 := by
  have hx := h.pos
  have hy := h.ypos
  have ht : √x ≤ 1/10^600 :=
    sqrt_le_iff.mpr ⟨by norm_num,h.small.trans_eq (by norm_num)⟩
  have he := (Octave.ell_bounds (show Octave.Tiny (√x) from
    ⟨by positivity,ht.trans (by norm_num)⟩)).2
  have hi : ell (x^8) = 2*ell ((√x)^8) := by
    rw [ell,ell,one_div,one_div,log_inv,log_inv,log_pow,log_pow,log_sqrt hx.le]
    ring
  have hu : y^4 ≤ 1600/√x := by
    rw [h.value,hi]
    rw [div_eq_mul_inv] at he ⊢
    linarith only [he]
  rw [show (12:ℕ)=4*3 by rfl,pow_mul]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 3)
    (sq_nonneg x)).trans ?_
  rw [show x^2=(√x)^3*√x by rw [←pow_succ,show 3+1=2*2 by rfl,pow_mul,sq_sqrt hx.le]]
  field_simp
  linarith only [ht]

theorem Link.use (h : Link x y) {a : ℕ} (ha : a ≤ 12) :
    x^2*y^a ≤ 1/10^550 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one ha) (sq_nonneg x)).trans h.budget

def angular (x y : ℝ) := x^2*y
def normal (x y : ℝ) := x^4/y^2

theorem Link.density (h : Link x y) : (angular x y)^2*normal x y = x^8 := by
  have hx := h.pos
  have hy := h.ypos
  unfold angular normal
  field_simp

theorem Link.widths (h : Link x y) : Widths (angular x y) (normal x y) := by
  have hx := h.pos
  have hy := h.ypos
  unfold angular normal
  refine ⟨by positivity,by positivity,?_,?_,?_,?_⟩
  · simpa only [pow_one] using (h.use (by norm_num : 1 ≤ 12)).trans
      (by norm_num : (1:ℝ)/10^550 ≤ 1/10^500)
  · field_simp
    exact one_le_pow₀ h.one
  · field_simp
    linarith only [h.use (by norm_num : 5 ≤ 12)]
  · field_simp
    exact (h.use (by norm_num : 9 ≤ 12)).trans (by norm_num)

theorem Link.steps (h : Link x y) (hj : 4^j*height (angular x y) (normal x y) ≤ 12) :
    ((j:ℝ)+1)*normal x y ≤ (angular x y)^2 := by
  have hl : (4:ℝ)^j*x^8 ≤ 12 := by
    rw [←h.density]
    exact (mul_le_mul_of_nonneg_left h.widths.grid (by positivity)).trans hj
  have hx := h.pos
  have hy := h.ypos
  have ht := log_le_log (by positivity) hl
  rw [log_mul (by positivity) (by positivity),log_pow] at ht
  have h₁ := log_le_sub_one_of_pos (show (0:ℝ) < 4⁻¹ by norm_num)
  rw [log_inv] at h₁
  have hu : (j:ℝ)+1 ≤ y^4 := by
    rw [h.value]
    have he := (Octave.ell_bounds h.tiny).1
    rw [ell,one_div,log_inv] at he ⊢
    linarith only [he,ht,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) j),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)]
  unfold normal angular
  field_simp
  exact hu

end Spiral
end Moat
