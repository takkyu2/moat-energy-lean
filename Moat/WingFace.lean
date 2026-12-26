module

public import Moat.WingEstimate
public import Moat.GeometricSteps

/-! # Uniform control of the annular costs at the three angular scales
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Flight
open Moat.Side Moat.Across Moat.Spectral Moat.Power
variable {x d : ℝ} {L : ℕ} [NeZero L] {N j : ℕ} {ψ : Wave (Site L)}

theorem rootK (hx : 0 < x) (ht : kinetic ψ ≤ x^11200*volume L) :
    √(kinetic ψ) ≤ x^5600*√(volume L) := by
  refine (sqrt_le_sqrt ht).trans_eq ?_
  rw [sqrt_mul (by positivity),root_power hx 5600]

theorem rootC (hx : 0 < x) (ht : kinetic ψ ≤ x^11200*volume L)
    (a b : ℕ) (he : 2*b+a = 11200) :
    cost ψ (x^a) ≤ x^b * volume L := by
  have hv := volume_pos L
  rw [cost,sqrt_le_iff]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  refine (mul_le_mul_of_nonneg_left ht hv.le).trans_eq ?_
  rw [←he,pow_add,mul_comm 2 b,pow_mul]
  ring


omit [NeZero L] in
theorem combine (hx : 0 < x) {V : ℝ} (hv : 0 < V) :
    40000000000000000*x^1822*(x^3644/(x^1026)^2*√V + x^511*(x^1950*√V)/(x^1026)^2)*
      (x^1950*√V) +
    320000000000000000 * (12/x^1026*√V +
      (4*x^511/x^1822 + 600000000*(10000/x)/x^1026) * ((x^1950*√V)/(x^1026)^2)) *
      (x^5600*√V) =
    (40000000000000000*x^5364 + 40000000000000000*x^4181 + 1280000000000000000*x^4187 +
      3840000000000000000*x^4574 + 1920000000000000000000000000000*x^4471) * V := by
  field_simp
  generalize hs : √V = y
  have hy : y^2 = V := by rw [←hs,sq_sqrt hv.le]
  rw [←hy]
  ring

omit [NeZero L] in
theorem drop31 (h : Small x) :
    10000000000000000000000000000000*x^4181 ≤ x^4160 := by
  have h₁ := h.drop (by decide : 4180 < 4181) (by norm_num : (0:ℝ) ≤ 10000000000000000)
    le_rfl
  have h₂ := h.drop (by decide : 4160 < 4180) (by norm_num : (0:ℝ) ≤ 1000000000000000)
    (by norm_num)
  linarith only [h₁,h₂]

theorem bound (h : Small x) (hn : (N:ℝ) = x^3900*volume L)
    (ht : kinetic ψ ≤ x^11200*volume L) (hj : ((j:ℝ)+1)^2 ≤ 100000000/x^2)
    (hd : x^1026 ≤ d) (hd' : d ≤ x^1022) :
    faceCost ψ N j d (x^3644) ≤ x^4160*volume L := by
  have hx := h.1
  have hv := volume_pos L
  have hp : 0 < d := (pow_pos hx 1026).trans_le hd
  have hm : (j:ℝ)+1 ≤ 10000/x :=
    le_of_sq_le_sq (hj.trans_eq (by ring)) (by positivity)
  have hs : √d ≤ x^511 := (sqrt_le_sqrt hd').trans_eq (root_power hx 511)
  have he := rootK hx ht
  rw [faceCost,hn,sqrt_mul (by positivity : 0 ≤ x^3900),root_power hx 1950,
    root_power hx 1822]
  refine le_trans ?_ ((combine hx hv).trans_le ?_)
  · gcongr
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (drop31 h)) hv.le
  linarith only [h.mono (by decide : 4181 ≤ 5364),h.mono (by decide : 4181 ≤ 4187),
    h.mono (by decide : 4181 ≤ 4574),h.mono (by decide : 4181 ≤ 4471),show 0 < x^4181 by positivity]

end Flight
end Moat
