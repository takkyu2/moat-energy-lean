module

public import Moat.ApertureFace

/-! # Dominating each remainder by a strict power of the density parameter
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Sight
open Moat.Side Moat.Across Moat.Spectral Moat.Power
variable {x d : ℝ} {L : ℕ} [NeZero L] {N j : ℕ} {ψ : Wave (Site L)}


theorem tail (hx : 0 < x) (ht : kinetic ψ ≤ x^10020 * volume L)
    (a b : ℕ) (he : b + a*2 = 10020) :
    kinetic ψ / (x^a)^2 ≤ x^b*volume L := by
  rw [div_le_iff₀ (by positivity)]
  refine ht.trans_eq ?_
  rw [←he,pow_add,pow_mul]
  ring

theorem escape (h : Small x) (hn : (N:ℝ) = x^3600*volume L)
    (ht : kinetic ψ ≤ x^10020*volume L) (hj : ((j:ℝ)+1)^2 ≤ 100000000/x^2) :
    escapeCost ψ N j (x^794) (x^2810) (x^2810) (x^3204) ≤ x^3602*volume L := by
  have hx := h.1
  have hv := volume_pos L
  have hc := rootC hx ht 2810 3605 (by decide)
  have hd := rootC hx ht 794 4613 (by decide)
  have hs : x^397*cost ψ (x^2810) ≤ x^4002*volume L :=
    (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring)
  have hm (a : ℕ) (ha : 3602 < a) : 1000000000*x^a*volume L ≤ x^3602 * volume L :=
    mul_le_mul_of_nonneg_right (h.drop ha (by norm_num) (by norm_num)) hv.le
  rw [escapeCost,arcCost,root_power hx 397]
  linarith only [bound h hn ht hj le_rfl (h.mono (by decide)),hd,hs,
    tail hx ht 2810 4400 (by decide),
    hm 3604 (by decide),hm 4400 (by decide),hm 4002 (by decide),
    hm 4000 (by decide),hm 4613 (by decide),show 0 ≤ x^3602 * volume L by positivity]

theorem off_tips (h : Small x) (hn : (N:ℝ) = x^3600*volume L)
    (ht : kinetic ψ ≤ x^10020*volume L) (hj : ((j:ℝ)+1)^2 ≤ 100000000/x^2) :
    √(escapeCost ψ N j (x^794) (x^2810) (x^2810) (x^3204)*(5*N)) ≤
      3*x^3601*volume L := by
  have hx := h.1
  have hv := volume_pos L
  rw [sqrt_le_iff]
  refine ⟨by positivity,(mul_le_mul_of_nonneg_right (escape h hn ht hj) (by positivity)).trans ?_⟩
  rw [hn]
  linarith only [show 0 ≤ x^7202*volume L^2 by positivity]

theorem expense (h : Small x) (hn : (N:ℝ) = x^3600*volume L)
    (ht : kinetic ψ ≤ x^10020*volume L) :
    Aperture.toll ψ N (x^792) (x^2810) ≤ 2*x^4000*volume L := by
  have hx := h.1
  have hv := volume_pos L
  have ha : √(kinetic ψ*N)/x^2810 ≤ x^4000*volume L := by
    rw [div_le_iff₀ (by positivity),sqrt_le_iff]
    refine ⟨by positivity,(mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans_eq ?_⟩
    rw [hn]
    ring
  have hb : x^396*cost ψ (x^2810) ≤ x^4001*volume L :=
    (mul_le_mul_of_nonneg_left (rootC hx ht 2810 3605 (by decide)) (by positivity)).trans_eq (by ring)
  rw [Aperture.toll,root_power hx 396]
  linarith only [ha,hb,mul_le_mul_of_nonneg_right (h.mono (by decide : 4000 ≤ 4001)) hv.le]

theorem last (h : Small x) (hn : (N:ℝ) = x^3600*volume L)
    (ht : kinetic ψ ≤ x^10020*volume L) (hj : ((j:ℝ)+1)^2 ≤ 100000000/x^2) :
    16*(1/x^396)*(faceCost ψ N j (x^792) (x^3204) + 36*cost ψ (x^792) +
      4000*Aperture.toll ψ N (x^792) (x^2810)) ≤ 128592*x^3604*volume L := by
  have hx := h.1
  have hv := volume_pos L
  have he : faceCost ψ N j (x^792) (x^3204) ≤ x^4000*volume L :=
    bound h hn ht hj (h.mono (by decide)) (h.mono (by decide))
  have hc := (rootC hx ht 792 4614 (by decide)).trans
    (mul_le_mul_of_nonneg_right (h.mono (by decide : 4000 ≤ 4614)) hv.le)
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add he
    (mul_le_mul_of_nonneg_left hc (by norm_num)))
    (mul_le_mul_of_nonneg_left (expense h hn ht) (by norm_num))) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem impossible (h : Small x) (hn : (N:ℝ) = x^3600*volume L)
    (ht : kinetic ψ ≤ x^10020*volume L) (hj : ((j:ℝ)+1)^2 ≤ 100000000/x^2) :
    2*Aperture.wingCost ψ N j (x^794) (x^792) (x^2810) (x^3204) (1/x^396) +
      escapeCost ψ N j (x^794) (x^2810) (x^2810) (x^3204) < N := by
  have hx := h.1
  have hv := volume_pos L
  have hc := rootC hx ht 2810 3605 (by decide)
  have he : faceCost ψ N j (8*x^792) (x^3204) ≤ x^4000*volume L :=
    bound h hn ht hj ((h.mono (by decide : 792 ≤ 794)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))) (h.drop (by decide) (by norm_num) (by norm_num))
  have hm (a : ℕ) (ha : 3600 < a) : 1000000000*x^a*volume L ≤ x^3600*volume L :=
    mul_le_mul_of_nonneg_right (h.drop ha (by norm_num) (by norm_num)) hv.le
  unfold Aperture.wingCost
  linarith only [hn,hc,he,off_tips h hn ht hj,escape h hn ht hj,last h hn ht hj,
    hm 4000 (by decide),hm 3605 (by decide),hm 3604 (by decide),hm 3602 (by decide),
    hm 3601 (by decide),show 0 < x^3600*volume L by positivity]

end Sight
end Moat
