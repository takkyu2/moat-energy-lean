module

public import Moat.AxisCost

/-! # Balancing the population bounds at explicit powers of the density
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Power
open Moat.Spectral
variable {x : ℝ} {L : ℕ} [NeZero L] {N : ℕ} {ψ : Wave (Site L)}

def Small (x : ℝ) := 0 < x ∧ 10000000000000000*x ≤ 1

omit [NeZero L] in
theorem Small.one (h : Small x) : x ≤ 1 := by linarith [h.2]

omit [NeZero L] in
theorem Small.mono (h : Small x) {a b : ℕ} (hab : a ≤ b) : x^b ≤ x^a :=
  pow_le_pow_of_le_one h.1.le h.one hab

omit [NeZero L] in
theorem Small.drop (h : Small x) {a b : ℕ} (hab : a < b) {c : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 10000000000000000) : c*x^b ≤ x^a := by
  refine (mul_le_mul_of_nonneg_left (h.mono hab) hc).trans ?_
  rw [pow_succ,mul_left_comm]
  exact mul_le_of_le_one_right (by have := h.1;positivity)
    ((mul_le_mul_of_nonneg_right hc' h.1.le).trans h.2)

omit [NeZero L] in
theorem root_power (hx : 0 < x) (n : ℕ) : √(x^(2*n)) = x^n := by
  rw [mul_comm,pow_mul,sqrt_sq (by positivity)]

omit [NeZero L] in
theorem price (hx : 0 < x) :
    defectPrice (x^18040) (x^406) (x^1620) = 200000*x^3750 := by
  rw [defectPrice,root_power (n:=9020) hx]
  field_simp

theorem kineticRoot (hx : 0 < x) (ht : kinetic ψ ≤ x^239800*volume L)
    (a b : ℕ) (he : 2*b+a = 239800) :
    cost ψ (x^a) ≤ x^b * volume L := by
  have hv := volume_pos L
  rw [cost,sqrt_le_iff]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  refine (mul_le_mul_of_nonneg_left ht hv.le).trans_eq ?_
  rw [←he,pow_add,mul_comm 2 b,pow_mul]
  ring

theorem kineticZero (hx : 0 < x) (ht : kinetic ψ ≤ x^239800*volume L) :
    √(volume L * kinetic ψ) ≤ x^119900 * volume L := by
  simpa only [cost,pow_zero,div_one] using kineticRoot hx ht 0 119900 (by decide)

theorem baseRoot (hx : 0 < x) (hn : (N:ℝ) = x^80000*volume L) :
    base L N (x^79394) = x^79697 * volume L := by
  have hv := volume_pos L
  unfold base
  rw [hn]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [sq_sqrt (by positivity)]
  ring

theorem pair_small (h : Small x) (hn : (N:ℝ) = x^80000*volume L)
    (ht : kinetic ψ ≤ x^239800*volume L) :
    pairCost ψ N (x^79394) (x^18040) (x^406) (x^1620) ≤
      9000000*x^83447 * volume L := by
  have hx := h.1
  have hv := volume_pos L
  have hc := (kineticRoot hx ht 79394 80203 (by decide)).trans
    (mul_le_mul_of_nonneg_right (h.mono (by decide : 79697 ≤ 80203)) hv.le)
  rw [pairCost,price hx,baseRoot hx hn]
  have he : 32 * √(volume L * kinetic ψ)/(x^18040)^2 ≤ 32*x^83447*volume L := by
    apply le_trans (b := 32*x^83820*volume L)
    · rw [div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (kineticZero hx ht)
        (show (0:ℝ) ≤ 32 by norm_num)).trans_eq (by ring)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.mono (by decide))
        (by norm_num)) hv.le
  linarith only [he,mul_le_mul_of_nonneg_left hc (show 0 ≤ x^3750 by positivity),
    show 0 < x^83447 * volume L by positivity]

theorem zone_small (h : Small x) (hn : (N:ℝ) = x^80000*volume L)
    (ht : kinetic ψ ≤ x^239800*volume L) :
    2 * zoneCost ψ N (x^79394) (x^18040) (x^406) (x^1620) ≤
      1000000000*x^80203 * volume L := by
  have hx := h.1
  have hv := volume_pos L
  have hc := kineticRoot hx ht 79394 80203 (by decide)
  have hd := mul_le_mul_of_nonneg_right (h.mono (by decide : 80203 ≤ 80204)) hv.le
  have hp : 8*(2/x^1620)^2 * pairCost ψ N (x^79394) (x^18040) (x^406) (x^1620) ≤
      288000000*x^80203*volume L := by
    refine (mul_le_mul_of_nonneg_left (pair_small h hn ht) (by positivity)).trans ?_
    rw [show 8*(2/x^1620)^2 * (9000000*x^83447 * volume L) =
      288000000*x^80207*volume L by field_simp;norm_num]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.mono (by decide))
      (by norm_num)) hv.le
  rw [zoneCost,root_power (n:=810) hx]
  linarith only [hc,hd,hp,show 0 < x^80203 * volume L by positivity]

theorem cross_small (h : Small x) (L : ℕ) [NeZero L] :
    18*√(x^79798*volume L*(1000000000*x^80203*volume L)) ≤ x^80000*volume L/4 := by
  have hx := h.1
  have hv := volume_pos L
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (h.drop (by decide : 160000 < 160001)
    (by norm_num : (0:ℝ) ≤ 5184000000000) (by norm_num)) (sq_nonneg (volume L))]

theorem hard_excludes (hψ : State .hard N ψ) (h : Small x)
    (hn : (N:ℝ) = x^80000*volume L) (hL : 1 ≤ x^79798*L) :
    x^239800*volume L < kinetic ψ := by
  by_contra! ht
  have hx := h.1
  have hv := volume_pos L
  have hr := h.mono (by decide : 79798 ≤ 80000)
  have hd : 3*x^1620 ≤ x^406 := h.drop (by decide) (by norm_num) (by norm_num)
  have hh : 100*(3*x^18040) ≤ (x^406)^7 := by
    rw [←pow_mul,←mul_assoc]
    exact h.drop (by decide) (by norm_num) (by norm_num)
  have he := axis_inequality hψ (show 0 < x^406 by positivity) (pow_le_one₀ hx.le h.one)
    (show 0 < x^1620 by positivity) hd (show 0 < x^79798 by positivity)
    (h.mono (by decide : 79394 ≤ 79798)) (h.mono (by decide)) hL
    (hn.le.trans (mul_le_mul_of_nonneg_right hr hv.le)) (h.mono (by decide)) hh (zone_small h hn ht)
  rw [root_power (n:=203) hx,hn] at he
  have hf : kinetic ψ / (x^79798)^2 ≤ x^80204 * volume L := by
    rw [div_le_iff₀ (by positivity)]
    exact ht.trans_eq (by ring)
  have hb := kineticRoot hx ht 79798 80001 (by decide)
  have hp := cross_small h L
  have hm (a : ℕ) (ha : 80000 < a) :
      1000000000000*x^a*volume L ≤ x^80000 * volume L :=
    mul_le_mul_of_nonneg_right (h.drop ha (by norm_num) (by norm_num)) hv.le
  linarith only [he,hf,hb,hp,hm 80001 (by decide),hm 80203 (by decide),
    hm 80204 (by decide),show 0 < x^80000 * volume L by positivity]

end Power
end Moat
