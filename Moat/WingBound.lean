module

public import Moat.WingFace

/-! # Dominating each remainder by a strict power of the density parameter
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Flight
open Moat.Side Moat.Across Moat.Spectral Moat.Power
variable {x d : ℝ} {L : ℕ} [NeZero L] {N j : ℕ} {ψ : Wave (Site L)}


theorem tail (hx : 0 < x) (ht : kinetic ψ ≤ x^11200 * volume L)
    (a b : ℕ) (he : b + a*2 = 11200) :
    kinetic ψ / (x^a)^2 ≤ x^b*volume L := by
  rw [div_le_iff₀ (by positivity)]
  refine ht.trans_eq ?_
  rw [←he,pow_add,pow_mul]
  ring

theorem escape (h : Small x) (hn : (N:ℝ) = x^3900*volume L)
    (ht : kinetic ψ ≤ x^11200*volume L) (hj : ((j:ℝ)+1)^2 ≤ 100000000/x^2) :
    escapeCost ψ N j (x^1026) (x^3390) (x^2878) (x^3644) ≤ x^3902*volume L := by
  have hx := h.1
  have hv := volume_pos L
  have hc := rootC hx ht 2878 4161 (by decide)
  have hd := rootC hx ht 1026 5087 (by decide)
  have hs : x^513*cost ψ (x^2878) ≤ x^4674*volume L :=
    (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring)
  have hm (a : ℕ) (ha : 3902 < a) : 1000000000*x^a*volume L ≤ x^3902 * volume L :=
    mul_le_mul_of_nonneg_right (h.drop ha (by norm_num) (by norm_num)) hv.le
  rw [escapeCost,arcCost,root_power hx 513]
  linarith only [bound h hn ht hj le_rfl (h.mono (by decide)),hd,hs,
    tail hx ht 3390 4420 (by decide),tail hx ht 2878 5444 (by decide),
    hm 3904 (by decide),hm 4420 (by decide),hm 5444 (by decide),hm 4674 (by decide),
    hm 4160 (by decide),hm 5087 (by decide),show 0 ≤ x^3902 * volume L by positivity]

theorem off_tips (h : Small x) (hn : (N:ℝ) = x^3900*volume L)
    (ht : kinetic ψ ≤ x^11200*volume L) (hj : ((j:ℝ)+1)^2 ≤ 100000000/x^2) :
    √(escapeCost ψ N j (x^1026) (x^3390) (x^2878) (x^3644)*(5*N)) ≤
      3*x^3901*volume L := by
  have hx := h.1
  have hv := volume_pos L
  rw [sqrt_le_iff]
  refine ⟨by positivity,(mul_le_mul_of_nonneg_right (escape h hn ht hj) (by positivity)).trans ?_⟩
  rw [hn]
  linarith only [show 0 ≤ x^7802*volume L^2 by positivity]

theorem remote (hx : 0 < x) (hn : (N:ℝ) = x^3900*volume L)
    (ht : kinetic ψ ≤ x^11200*volume L) :
    √(kinetic ψ/(x^3390)^2*(2*N)) ≤ 2*x^4160*volume L := by
  have hv := volume_pos L
  rw [sqrt_le_iff]
  refine ⟨by positivity,(mul_le_mul_of_nonneg_right (tail hx ht 3390 4420 (by decide))
    (by positivity)).trans ?_⟩
  rw [hn]
  linarith only [show 0 ≤ x^8320*volume L^2 by positivity]

theorem last (h : Small x) (hn : (N:ℝ) = x^3900*volume L)
    (ht : kinetic ψ ≤ x^11200*volume L) (hj : ((j:ℝ)+1)^2 ≤ 100000000/x^2) :
    16*(1/x^256)*(faceCost ψ N j (x^1024) (x^3644) + 36*cost ψ (x^2878) +
      √(kinetic ψ/(x^3390)^2*(2*N))) ≤ 624*x^3904*volume L := by
  have hx := h.1
  have hv := volume_pos L
  have he : faceCost ψ N j (x^1024) (x^3644) ≤ x^4160*volume L :=
    bound h hn ht hj (h.mono (by decide)) (h.mono (by decide))
  have hc := (rootC hx ht 2878 4161 (by decide)).trans
    (mul_le_mul_of_nonneg_right (h.mono (by decide : 4160 ≤ 4161)) hv.le)
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add he
    (mul_le_mul_of_nonneg_left hc (by norm_num))) (remote hx hn ht)) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem impossible (h : Small x) (hn : (N:ℝ) = x^3900*volume L)
    (ht : kinetic ψ ≤ x^11200*volume L) (hj : ((j:ℝ)+1)^2 ≤ 100000000/x^2) :
    2*wingCost ψ N j (x^1026) (x^1024) (x^3390) (x^2878) (x^3644) (1/x^256) +
      escapeCost ψ N j (x^1026) (x^3390) (x^2878) (x^3644) < N := by
  have hx := h.1
  have hv := volume_pos L
  have hc := rootC hx ht 3390 3905 (by decide)
  have he : faceCost ψ N j (8*x^1024) (x^3644) ≤ x^4160*volume L :=
    bound h hn ht hj ((h.mono (by decide : 1024 ≤ 1026)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))) (h.drop (by decide) (by norm_num) (by norm_num))
  have hm (a : ℕ) (ha : 3900 < a) : 1000000000*x^a*volume L ≤ x^3900*volume L :=
    mul_le_mul_of_nonneg_right (h.drop ha (by norm_num) (by norm_num)) hv.le
  unfold wingCost
  linarith only [hn,hc,he,off_tips h hn ht hj,escape h hn ht hj,last h hn ht hj,
    hm 4160 (by decide),hm 3905 (by decide),hm 3904 (by decide),hm 3902 (by decide),
    hm 3901 (by decide),show 0 < x^3900*volume L by positivity]

end Flight
end Moat
