module

public import Moat.ApertureEstimate
public import Moat.GeometricSteps

/-! # Uniform control of the annular costs at the three angular scales
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Sight
open Moat.Side Moat.Across Moat.Spectral Moat.Power
variable {x d : ℝ} {L : ℕ} [NeZero L] {N j : ℕ} {ψ : Wave (Site L)}

theorem rootK (hx : 0 < x) (ht : kinetic ψ ≤ x^10020*volume L) :
    √(kinetic ψ) ≤ x^5010*√(volume L) := by
  refine (sqrt_le_sqrt ht).trans_eq ?_
  rw [sqrt_mul (by positivity),root_power hx 5010]

theorem rootC (hx : 0 < x) (ht : kinetic ψ ≤ x^10020*volume L)
    (a b : ℕ) (he : 2*b+a = 10020) :
    cost ψ (x^a) ≤ x^b * volume L := by
  have hv := volume_pos L
  rw [cost,sqrt_le_iff]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  refine (mul_le_mul_of_nonneg_left ht hv.le).trans_eq ?_
  rw [←he,pow_add,mul_comm 2 b,pow_mul]
  ring


omit [NeZero L] in
theorem combine (hx : 0 < x) {V : ℝ} (hv : 0 < V) :
    40000000000000000*x^1602*(x^3204/(x^794)^2*√V + x^395*(x^1800*√V)/(x^794)^2)*
      (x^1800*√V) +
    320000000000000000 * (12/x^794*√V +
      (4*x^395/x^1602 + 600000000*(10000/x)/x^794) * ((x^1800*√V)/(x^794)^2)) *
      (x^5010*√V) =
    (40000000000000000*x^5018 + 40000000000000000*x^4009 + 1280000000000000000*x^4015 +
      3840000000000000000*x^4216 + 1920000000000000000000000000000*x^4427) * V := by
  field_simp
  generalize hs : √V = y
  have hy : y^2 = V := by rw [←hs,sq_sqrt hv.le]
  rw [←hy]
  ring

omit [NeZero L] in
theorem drop31 (h : Small x) :
    10000000000000000000000000000000*x^4009 ≤ x^4000 := by
  have h₁ := h.drop (by decide : 4008 < 4009) (by norm_num : (0:ℝ) ≤ 10000000000000000)
    le_rfl
  have h₂ := h.drop (by decide : 4000 < 4008) (by norm_num : (0:ℝ) ≤ 1000000000000000)
    (by norm_num)
  linarith only [h₁,h₂]

theorem bound (h : Small x) (hn : (N:ℝ) = x^3600*volume L)
    (ht : kinetic ψ ≤ x^10020*volume L) (hj : ((j:ℝ)+1)^2 ≤ 100000000/x^2)
    (hd : x^794 ≤ d) (hd' : d ≤ x^790) :
    faceCost ψ N j d (x^3204) ≤ x^4000*volume L := by
  have hx := h.1
  have hv := volume_pos L
  have hp : 0 < d := (pow_pos hx 794).trans_le hd
  have hm : (j:ℝ)+1 ≤ 10000/x :=
    le_of_sq_le_sq (hj.trans_eq (by ring)) (by positivity)
  have hs : √d ≤ x^395 := (sqrt_le_sqrt hd').trans_eq (root_power hx 395)
  have he := rootK hx ht
  rw [faceCost,hn,sqrt_mul (by positivity : 0 ≤ x^3600),root_power hx 1800,
    root_power hx 1602]
  refine le_trans ?_ ((combine hx hv).trans_le ?_)
  · gcongr
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (drop31 h)) hv.le
  linarith only [h.mono (by decide : 4009 ≤ 5018),h.mono (by decide : 4009 ≤ 4015),
    h.mono (by decide : 4009 ≤ 4216),h.mono (by decide : 4009 ≤ 4427),show 0 < x^4009 by positivity]

end Sight
end Moat
