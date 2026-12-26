module

public import Moat.ClusterBound
public import Mathlib.Tactic.GCongr

/-! # Explicit bounds for the parameters of the three-site trial
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
namespace Tune
variable {x a : ℝ}

theorem gain (hx : 0 < x) (hx' : x ≤ 1/65536) (j k : ℕ) (h : j < k) :
    x^k ≤ x^j/65536 := by
  have hh : x^k ≤ x^(j+1) := pow_le_pow_of_le_one hx.le (by linarith) h
  rw [pow_succ] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hx' (show 0 ≤ x^j by positivity)]

theorem smallness (hx : 0 < x) (hx' : x ≤ 1/65536) (ha : x^96 ≤ a) (ha' : a ≤ x^94) :
    x^64 ≤ 1/4 ∧ x^28 + 3*(6*x^64*x⁻¹^2*x^28) ≤ 1/8 ∧
    6*x^64*x⁻¹^2*a + 6*(x^64)^2*x⁻¹^2*a + 6*x^64*x⁻¹^2*x^28*x^64 ≤ a/4 ∧
    8*(x^64)^3*x⁻¹^2 ≤ a/4 ∧ 8*a ≤ x^64 := by
  have he : x^64*x⁻¹^2 = x^62 := by field_simp
  have h₂ : (x^64)^2*x⁻¹^2 = x^126 := by field_simp
  have h₃ : (x^64)^3*x⁻¹^2 = x^190 := by field_simp
  have h1 := gain hx hx'
  simp only [mul_assoc (6:ℝ) (x^64) (x⁻¹^2),mul_assoc (6:ℝ) ((x^64)^2) (x⁻¹^2),
    mul_assoc (8:ℝ) ((x^64)^3) (x⁻¹^2),he,h₂,h₃]
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [h1 0 64 (by decide)]
  · linarith only [h1 0 28 (by decide),h1 0 90 (by decide)]
  · linarith only [mul_le_mul_of_nonneg_left ha' (show 0 ≤ x^62 by positivity),
      mul_le_mul_of_nonneg_left ha' (show 0 ≤ x^126 by positivity),ha,
      h1 96 156 (by decide),h1 96 220 (by decide),h1 96 154 (by decide),
      show 0 ≤ x^96 by positivity]
  · linarith only [ha,h1 96 190 (by decide),show 0 ≤ x^96 by positivity]
  · linarith only [ha',h1 64 94 (by decide),show 0 ≤ x^64 by positivity]

theorem quad_bound (hx : 0 < x) (hx' : x ≤ 1/65536) (ha' : a ≤ x^94) :
    6*x^62*a + 6*x^126*a + 6*x^90*(x^64+12*a) ≤ x^153 := by
  have h1 := gain hx hx'
  linarith only [mul_le_mul_of_nonneg_left ha' (show 0 ≤ x^62 by positivity),
    mul_le_mul_of_nonneg_left ha' (show 0 ≤ x^126 by positivity),
    mul_le_mul_of_nonneg_left ha' (show 0 ≤ x^90 by positivity),
    h1 153 156 (by decide),h1 153 220 (by decide),h1 153 154 (by decide),
    h1 153 184 (by decide), show 0 ≤ x^153 by positivity]

theorem pair_bound {Y : ℝ} (hx : 0 < x) (hx' : x ≤ 1/65536)
    (ha' : a ≤ x^94) (hy' : Y ≤ x^153) :
    pairCap (x^64) a (x^28) (6*x^90) Y (8*x^190) ≤ x^121 := by
  refine (show pairCap (x^64) a (x^28) (6*x^90) Y (8*x^190) ≤
      pairCap (x^64) (x^94) (x^28) (6*x^90) (x^153) (8*x^190)
    from by unfold pairCap; gcongr).trans ?_
  unfold pairCap
  have h1 := gain hx hx' 121
  linarith only [h1 128 (by decide),h1 158 (by decide),h1 122 (by decide),
    h1 153 (by decide),h1 190 (by decide),h1 217 (by decide),h1 181 (by decide),
    h1 184 (by decide),h1 243 (by decide),show 0 ≤ x^121 by positivity]

theorem loss_bound {Y p : ℝ} (hx : 0 < x) (hx' : x ≤ 1/65536)
    (ha : 0 ≤ a) (ha' : a ≤ x^94) (hy' : Y ≤ x^153)
    (hp : p ≤ x^121) :
    lossCap (x^64) a (x^28) (6*x^90) Y (8*x^190) p ≤ x^176 := by
  refine (show lossCap (x^64) a (x^28) (6*x^90) Y (8*x^190) p ≤
      lossCap (x^64) (x^94) (x^28) (6*x^90) (x^153) (8*x^190) (x^121)
    from by unfold lossCap; gcongr).trans ?_
  unfold lossCap
  have h1 := gain hx hx' 176
  linarith only [h1 190 (by decide),h1 217 (by decide),h1 177 (by decide),
    h1 188 (by decide),h1 181 (by decide),h1 243 (by decide),show 0 ≤ x^176 by positivity]

def major (x A : ℝ) := 256 * A * x^96
def driftCost (x A : ℝ) := 768 * x^160 / A

theorem major_bounds {A : ℝ} (hx : 0 < x) (hx' : x ≤ 1/65536)
    (hA : 1 ≤ A) (hAx : A*x ≤ 1) :
    x^96 ≤ major x A ∧ major x A ≤ x^94 := by
  unfold major
  constructor
  · exact le_mul_of_one_le_left (by positivity) (by linarith)
  · linarith only [mul_le_mul_of_nonneg_right hAx (show 0 ≤ x^95 by positivity),
      mul_le_mul_of_nonneg_right hx' (show 0 ≤ x^94 by positivity),show 0 ≤ x^94 by positivity]

theorem cap_estimate {A : ℝ} (hx : 0 < x) (hx' : x ≤ 1/65536)
    (hA : 1 ≤ A) (hAx : A*x ≤ 1) :
    trimerCap (x^64) (major x A) (x^28) (driftCost x A) (192*major x A)
      (x⁻¹^2) (4/A^2) ≤ 20000*x^160/A := by
  have hA₀ : 0 < A := by linarith
  let a := major x A
  let b := driftCost x A
  have ha : 0 ≤ a := by unfold a major; positivity
  have ha' : a ≤ x^94 := (major_bounds hx hx' hA hAx).2
  let Y := 6*x^62*a + 6*x^126*a + 6*x^90*(x^64+12*a)
  let p := pairCap (x^64) a (x^28) (6*x^90) Y (8*x^190)
  have hy : Y ≤ x^153 := quad_bound hx hx' ha'
  have hp : p ≤ x^121 := pair_bound hx hx' ha' hy
  have he := loss_bound hx hx' ha ha' hy hp
  have hc : 192*a*(4*a) + 18*x^126*a + 18*x^90*(8*a+p) +
      3*lossCap (x^64) a (x^28) (6*x^90) Y (8*x^190) p ≤ x^161 := by
    have hh := gain hx hx' 161
    linarith only [pow_le_pow_left₀ ha ha' 2,
      mul_le_mul_of_nonneg_left ha' (show 0 ≤ x^126 by positivity),
      mul_le_mul_of_nonneg_left ha' (show 0 ≤ x^90 by positivity),
      mul_le_mul_of_nonneg_left hp (show 0 ≤ x^90 by positivity),
      hh 188 (by decide),hh 220 (by decide),hh 184 (by decide),hh 211 (by decide),
      hh 176 (by decide),he,show 0 ≤ x^161 by positivity]
  have h0 : 8*(4/A^2)*x^64*a = 8192*x^160/A := by unfold a major; field_simp; ring
  have h1 : 4*x⁻¹^2*x^64*b = 3072*x^222/A := by unfold b driftCost; field_simp; norm_num
  have h2 : b = 768*x^160/A := rfl
  have h3 : 3072*x^222/A ≤ 3072*x^160/A :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx.le (by linarith) (by decide : (160:ℕ) ≤ 222))
      (by norm_num)) hA₀.le
  have h4 : x^161 ≤ x^160/A := by
    rw [le_div_iff₀ hA₀]
    linarith only [mul_le_mul_of_nonneg_left hAx (show 0 ≤ x^160 by positivity)]
  have h5 : 0 ≤ x^160/A := by positivity
  unfold trimerCap clusterCap
  rw [show 6*x^64*x⁻¹^2 = 6*x^62 by field_simp,
    show 6*(x^64)^2*x⁻¹^2 = 6*x^126 by field_simp,
    show 6*x^62*x^28 = 6*x^90 by ring,
    show 8*(x^64)^3*x⁻¹^2 = 8*x^190 by field_simp,
    show 18*(x^64)^2*x⁻¹^2 = 18*x^126 by field_simp,
    show 18*x^64*x⁻¹^2*x^28 = 18*x^90 by field_simp]
  change 192*a*(4*a)+b + (8*(4/A^2)*x^64*a+4*x⁻¹^2*x^64*b +
    18*x^126*a+18*x^90*(8*a+p)+3*lossCap (x^64) a (x^28) (6*x^90) Y (8*x^190) p) ≤ _
  rw [h0,h1]
  simp only [div_eq_mul_inv] at h2 h3 h4 h5 ⊢
  linarith only [hc,h2,h3,h4,h5]

theorem cap_square {A : ℝ} (hx : 0 < x) (hx' : x ≤ 1/65536)
    (hA : 1 ≤ A) (hAx : A*x ≤ 1) :
    (trimerCap (x^64) (major x A) (x^28) (driftCost x A) (192*major x A)
      (x⁻¹^2) (4/A^2))^2 ≤ 400000000*(x^64)^5/A^2 := by
  have hA₀ : 0 < A := by linarith
  refine (pow_le_pow_left₀ ?_ (cap_estimate hx hx' hA hAx) 2).trans_eq (by ring)
  simp only [trimerCap,clusterCap,lossCap,pairCap,major,driftCost]
  positivity

end Tune
end HC
end Moat
