module

public import Moat.GeometricSteps
public import Moat.InnerMass

/-! # Power balance with self-consistent control of the normal term
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Refined
open Moat.Spectral Moat.Power Moat.Chords
variable {x : ℝ} {L : ℕ} [NeZero L] {N : ℕ} {ψ : Wave (Site L)}

theorem root_cost (hx : 0 < x) (ht : kinetic ψ ≤ x^4700*volume L)
    (a b : ℕ) (he : 2*b+a = 4700) :
    cost ψ (x^a) ≤ x^b * volume L := by
  have hv := volume_pos L
  rw [cost,sqrt_le_iff]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  refine (mul_le_mul_of_nonneg_left ht hv.le).trans_eq ?_
  rw [←he,pow_add,mul_comm 2 b,pow_mul]
  ring

theorem root_zero (hx : 0 < x) (ht : kinetic ψ ≤ x^4700*volume L) :
    √(volume L * kinetic ψ) ≤ x^2350 * volume L := by
  simpa only [cost,pow_zero,div_one] using root_cost hx ht 0 2350 (by decide)

theorem fee_small (h : Small x) (hn : (N:ℝ) = x^1600 * volume L)
    (ht : kinetic ψ ≤ x^4700*volume L) {j : ℕ}
    (hj : ((j:ℝ)+1)^2 ≤ 100000000/x^2) :
    uniformFee ψ N j (x^308) (x^1600) ≤ 2*x^1703 * volume L := by
  have hx := h.1
  have hv := volume_pos L
  have hp : 0 < lip (x^308) := lip_pos (by positivity)
  have h₀ : √(N*volume L) = x^800 * volume L := by
    rw [hn]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [sq_sqrt (by positivity)]
    ring
  rw [uniformFee,h₀]
  have hb : 100000000/x^2 * 144000000 * lip (x^308) * (x^2350*volume L) =
      288000000000000000000*x^1732 * volume L := by
    rw [lip]
    field_simp
    norm_num
  have hc : 20000000*lip (x^308)*x^1600*(x^800*volume L) =
      400000000000*x^1784 * volume L := by
    rw [lip]
    field_simp
    norm_num
  have he : 288000000000000000000*x^1732 ≤ x^1703 := by
    have h₁ := h.drop (by decide : 1704 < 1732) (by norm_num : (0:ℝ) ≤ 288000000000)
      (by norm_num)
    have h₂ := h.drop (by decide : 1703 < 1704) (by norm_num : (0:ℝ) ≤ 1000000000)
      (by norm_num)
    linarith only [h₁,h₂]
  rw [hc,show 2*x^1703 * volume L = x^1703 * volume L + x^1703 * volume L by ring]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (h.drop (by decide) (by norm_num)
    (by norm_num)) hv.le)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj
    (by norm_num : (0:ℝ) ≤ 144000000)) hp.le) (root_zero hx ht) (sqrt_nonneg _)
      (by positivity)).trans ?_
  rw [hb]
  exact mul_le_mul_of_nonneg_right he hv.le

theorem narrow_small (h : Small x) (hn : (N:ℝ) = x^1600*volume L)
    (ht : kinetic ψ ≤ x^4700*volume L) {j : ℕ} (hj : ((j:ℝ)+1)^2 ≤ 100000000/x^2) :
    2 * innerCost ψ N j (x^206) (x^308) (x^1498) (x^1600) ≤
      1000000000*x^1703 * volume L := by
  have hx := h.1
  have hv := volume_pos L
  have he : kinetic ψ / (x^1498)^2 ≤ x^1704 * volume L := by
    rw [div_le_iff₀ (by positivity)]
    exact ht.trans_eq (by ring)
  have hc := root_cost hx ht 1498 1601 (by decide)
  have hd := root_cost hx ht 308 2196 (by decide)
  have hb : √(x^205) ≤ x^102 := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by rw [←pow_mul];exact h.mono (by decide)⟩
  have hs : √(x^205)*cost ψ (x^1498) ≤ x^1703 * volume L :=
    (mul_le_mul hb hc (sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  rw [innerCost,root_power (n:=103) hx, show x^308/x^103 = x^205 by field_simp]
  linarith only [fee_small h hn ht hj,he,hs,hd,mul_le_mul_of_nonneg_right
    (h.mono (by decide : 1703 ≤ 2196)) hv.le,mul_le_mul_of_nonneg_right
    (h.mono (by decide : 1703 ≤ 1704)) hv.le,show 0 < x^1703 * volume L by positivity]

theorem cross_small (h : Small x) (L : ℕ) [NeZero L] :
    18*√(x^1498*volume L*(1000000000*x^1703*volume L)) ≤ x^1600*volume L/4 := by
  have hx := h.1
  have hv := volume_pos L
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (h.drop (by decide : 3200 < 3201)
    (by norm_num : (0:ℝ) ≤ 5184000000000) (by norm_num)) (sq_nonneg (volume L))]

theorem hard_excludes (hψ : State .hard N ψ) (h : Small x)
    (hn : (N:ℝ) = x^1600*volume L) (hL : 1 ≤ x^1600*L) :
    x^4700*volume L < kinetic ψ := by
  by_contra! ht
  have hx := h.1
  have hv := volume_pos L
  have hr := h.mono (by decide : 1498 ≤ 1600)
  have hd : 6*x^308 ≤ x^206 := h.drop (by decide) (by norm_num) (by norm_num)
  obtain ⟨j,hj,hj',hj''⟩ := reach h 1600 (by decide)
  have he := inner_estimate hψ (show 0 < x^206 by positivity) (pow_le_one₀ hx.le h.one)
    (show 0 < x^308 by positivity) hd (show 0 < x^1498 by positivity)
    le_rfl (by linarith only [h.mono (by decide : 1 ≤ 1498),h.2,hx,pow_one x])
    (h.mono (by decide)) (show 0 < x^1600 by positivity) hr hL hn.le j hj hj'
    (narrow_small h hn ht hj'')
  rw [root_power (n:=103) hx,hn] at he
  have hf : kinetic ψ / (x^1498)^2 ≤ x^1704 * volume L := by
    rw [div_le_iff₀ (by positivity)]
    exact ht.trans_eq (by ring)
  have hb := root_cost hx ht 1498 1601 (by decide)
  have hp := cross_small h L
  have hm (a : ℕ) (ha : 1600 < a) :
      1000000000000*x^a*volume L ≤ x^1600 * volume L :=
    mul_le_mul_of_nonneg_right (h.drop ha (by norm_num) (by norm_num)) hv.le
  linarith only [he,hf,hb,hp,hm 1601 (by decide),hm 1703 (by decide),
    hm 1704 (by decide),show 0 < x^1600 * volume L by positivity]

end Refined
end Moat
