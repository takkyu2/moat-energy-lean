module

public import Moat.SideTips
public import Moat.GeometricSteps

/-! # A choice of widths giving a lower exponent of 75/26
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Side
open Moat.Spectral Moat.Power Moat.Refined
variable {x : ℝ} {L : ℕ} [NeZero L] {N : ℕ} {ψ : Wave (Site L)}


theorem rootK (hx : 0 < x) (ht : kinetic ψ ≤ x^6000*volume L) :
    √(kinetic ψ) ≤ x^3000*√(volume L) := by
  refine (sqrt_le_sqrt ht).trans_eq ?_
  rw [sqrt_mul (by positivity),root_power hx 3000]

theorem rootC (hx : 0 < x) (ht : kinetic ψ ≤ x^6000*volume L)
    (a b : ℕ) (he : 2*b+a = 6000) :
    cost ψ (x^a) ≤ x^b * volume L := by
  have hv := volume_pos L
  rw [cost,sqrt_le_iff]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  refine (mul_le_mul_of_nonneg_left ht hv.le).trans_eq ?_
  rw [←he,pow_add,mul_comm 2 b,pow_mul]
  ring

omit [NeZero L] in
theorem combine_powers (hx : 0 < x) {V : ℝ} (hv : 0 < V) :
    40000000000000000* x^980 * (x^1960/(x^488)^2 * √V + x^244*(x^1040*√V)/(x^488)^2)*
      (x^1040*√V) +
    320000000000000000 * (12/x^488 * √V +
      (4*x^244/x^980 + 600000000*(10000/x)/x^488) * ((x^1040*√V)/(x^488)^2)) *
      (x^3000*√V) =
    (40000000000000000*x^3004 + 1320000000000000000*x^2328 +
      3840000000000000000*x^2512 + 1920000000000000000000000000000*x^2575) * V := by
  field_simp
  generalize hs : √V = y
  have hy : y^2 = V := by rw [←hs,sq_sqrt hv.le]
  rw [←hy]
  ring

omit [NeZero L] in
theorem drop31 (h : Small x) :
    10000000000000000000000000000000*x^2328 ≤ x^2326 := by
  have h₁ := h.drop (by decide : 2327 < 2328) (by norm_num : (0:ℝ) ≤ 10000000000000000)
    le_rfl
  have h₂ := h.drop (by decide : 2326 < 2327) (by norm_num : (0:ℝ) ≤ 1000000000000000)
    (by norm_num)
  linarith only [h₁,h₂]

theorem face_power (h : Small x) (hn : (N:ℝ) = x^2080*volume L)
    (ht : kinetic ψ ≤ x^6000*volume L) {j : ℕ} (hj : ((j:ℝ)+1)^2 ≤ 100000000/x^2) :
    faceCost ψ N j (x^488) (x^1960) ≤ x^2326*volume L := by
  have hx := h.1
  have hv := volume_pos L
  have hm : (j:ℝ)+1 ≤ 10000/x :=
    le_of_sq_le_sq (hj.trans_eq (by ring)) (by positivity)
  rw [faceCost,hn,sqrt_mul (by positivity : 0 ≤ x^2080),root_power hx 1040,
    root_power hx 980,root_power hx 244]
  refine le_trans ?_ ((combine_powers hx hv).trans_le ?_)
  · gcongr
    exact rootK hx ht
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (drop31 h)) hv.le
  linarith only [h.mono (by decide : 2328 ≤ 3004),h.mono (by decide : 2328 ≤ 2512),
    h.mono (by decide : 2328 ≤ 2575),show 0 < x^2328 by positivity]

theorem arc_power (h : Small x) (hn : (N:ℝ) = x^2080*volume L)
    (ht : kinetic ψ ≤ x^6000*volume L) {j : ℕ} (hj : ((j:ℝ)+1)^2 ≤ 100000000/x^2) :
    4*arcCost ψ N j (x^488) (x^1838) (x^1960) ≤ 1000000000*x^2323*volume L := by
  have hx := h.1
  have hv := volume_pos L
  have he : kinetic ψ / (x^1838)^2 ≤ x^2324 * volume L := by
    rw [div_le_iff₀ (by positivity)]
    exact ht.trans_eq (by ring)
  have hc := rootC hx ht 1838 2081 (by decide)
  have hd := rootC hx ht 488 2756 (by decide)
  have hs : x^244*cost ψ (x^1838) ≤ x^2325*volume L :=
    (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring)
  have hm (a : ℕ) (ha : 2323 ≤ a) := mul_le_mul_of_nonneg_right (h.mono ha) hv.le
  rw [arcCost,root_power hx 244]
  linarith only [face_power h hn ht hj,he,hs,hd,hm 2324 (by decide),hm 2325 (by decide),
    hm 2326 (by decide),hm 2756 (by decide),show 0 < x^2323 * volume L by positivity]

theorem cross_power (h : Small x) (L : ℕ) [NeZero L] :
    18*√(x^1838*volume L*(1000000000*x^2323*volume L)) ≤ x^2080*volume L/4 := by
  have hx := h.1
  have hv := volume_pos L
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (h.drop (by decide : 4160 < 4161)
    (by norm_num : (0:ℝ) ≤ 5184000000000) (by norm_num)) (sq_nonneg (volume L))]

theorem hard_excludes (hψ : State .hard N ψ) (h : Small x)
    (hn : (N:ℝ) = x^2080*volume L) (hL : 1 ≤ x^2080*L) :
    x^6000*volume L < kinetic ψ := by
  by_contra! ht
  have hx := h.1
  have hv := volume_pos L
  have hr := h.mono (by decide : 1960 ≤ 2080)
  have hd : x^488 ≤ 1/1000 := by
    linarith only [h.mono (by decide : 1 ≤ 488),h.2,hx,pow_one x]
  have hq : 100000000*x^1960 ≤ (x^488)^2 := by
    rw [←pow_mul]
    exact h.drop (by decide) (by norm_num) (by norm_num)
  have hr' : x^1838 ≤ 16*(x^488)^2 := by
    rw [←pow_mul]
    exact (h.mono (by decide : 488*2 ≤ 1838)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  obtain ⟨j,hj,hj',hj''⟩ := reach h 1960 (by decide)
  have he := axis_control hψ (by positivity) hd (by positivity : 0 < x^1838) le_rfl
    hr' (h.mono (by decide)) (by positivity) (h.mono (by decide : 1838 ≤ 1960))
    (hL.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)))
    (hn.trans_le (mul_le_mul_of_nonneg_right hr hv.le)) hq j hj hj' (arc_power h hn ht hj'')
  rw [hn] at he
  have hf : kinetic ψ / (x^1838)^2 ≤ x^2324 * volume L := by
    rw [div_le_iff₀ (by positivity)]
    exact ht.trans_eq (by ring)
  have hb := rootC hx ht 1838 2081 (by decide)
  have hp := cross_power h L
  have hm (a : ℕ) (ha : 2080 < a) :
      1000000000000*x^a*volume L ≤ x^2080 * volume L :=
    mul_le_mul_of_nonneg_right (h.drop ha (by norm_num) (by norm_num)) hv.le
  linarith only [he,hf,hb,hp,hm 2081 (by decide),hm 2323 (by decide),hm 2324 (by decide),
    hm 2326 (by decide),show 0 < x^2080 * volume L by positivity]

end Side
end Moat
