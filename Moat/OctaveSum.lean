module

public import Moat.OctaveResidual
public import Moat.FanReduction

/-! # Uniform cost of one annulus and summation over angles
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Octave
set_option exponentiation.threshold 2000
open Moat.Dual Moat.Spectral Moat.Aperture Moat.Side Moat.Seam Moat.Across

variable {L N j m : ℕ} [NeZero L] {ψ : Wave (Site L)} {x τ : ℝ}


open Moat.Fan Moat.Screen

theorem price_le (h : Tiny x) (ht : x^2 ≤ τ) :
    price (x^4) τ (margin x) coupling ≤ 10^15*τ/x^2 := by
  have hp := h.1
  have hx : 0 < x^2 := by positivity
  have hτ := hx.trans_le ht
  rw [Fan.price,margin,coupling]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  field_simp
  linarith only [pow_le_pow_left₀ hx.le ht 2,sq_nonneg τ]

theorem speed_le (h : Tiny x) (hn : (N:ℝ) = x^8*volume L)
    (ht : x^2 ≤ τ) (ht' : τ ≤ 1) (j : ℕ) :
    Glide.speed L N j (x^4) τ ≤ 2*((j:ℝ)+1)*√(volume L)/τ := by
  have hp := h.1
  have hτ : 0 < τ := lt_of_lt_of_le (by positivity) ht
  have hv := volume_pos L
  have h₁ : √(volume L/τ) ≤ √(volume L)/τ := by
    rw [sqrt_div hv.le]
    exact div_le_div_of_nonneg_left (sqrt_nonneg _) hτ (le_sqrt_of_sq_le
      (pow_le_of_le_one hτ.le ht' (by norm_num)))
  rw [Glide.speed,sqrt_N hn]
  refine (add_le_add h₁ le_rfl).trans ?_
  field_simp
  linarith only [Nat.cast_nonneg (α:=ℝ) j]

theorem count_price (h : Tiny x) (hn : (N:ℝ) = x^8*volume L)
    (ht : x^2 ≤ τ) (ht' : τ ≤ 1) (j : ℕ) :
    price (x^4) τ (margin x) coupling * (10^127*Glide.speed L N j (x^4) τ) ≤
      10^143*((j:ℝ)+1)*√(volume L)/x^2 := by
  have hp := h.1
  have hτ : 0 < τ := lt_of_lt_of_le (by positivity) ht
  have hv := volume_pos L
  have hf := Glide.speed_pos L N j (by positivity : 0 < x^4) hτ
  refine (mul_le_mul (price_le h ht)
    (mul_le_mul_of_nonneg_left (speed_le h hn ht ht' j) (by norm_num))
    (by positivity) (by positivity)).trans ?_
  field_simp
  norm_num

theorem cost_factor (h : Tiny x) (he : Low ψ j x) (hn : (N:ℝ) = x^8*volume L)
    (hj : 4^j*start x ≤ 12) :
    ((j:ℝ)+1)^2 * (x^4*start x*√N + (√j+1)*√(kinetic ψ)) ≤
      x^10*√(volume L)/10^319 := by
  have hv := volume_pos L
  have hp := h.1
  have hs := pow_le_pow_left₀ (by positivity) (stages h hj).2 2
  rw [mul_add,sqrt_N hn,start]
  refine (add_le_add le_rfl he).trans ?_
  field_simp
  linarith only [hs]

theorem local_toll (h : Tiny x) (hn : (N:ℝ) = x^8*volume L) (ht : x^2 ≤ τ)
    (ψ : Wave (Site L)) :
    toll ψ N (8*τ) (x^4*τ) ≤ 4*√(volume L)*√(kinetic ψ)/x^2 := by
  have hp := h.1
  have hτ : 0 < τ := lt_of_lt_of_le (by positivity) ht
  have hv := volume_pos L
  have hk := kinetic_nonneg ψ
  have h₁ : √(8*τ)*cost ψ (x^4*τ) ≤ 3*√(volume L)*√(kinetic ψ)/x^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [cost,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),div_pow,mul_pow,
      mul_pow,sq_sqrt hk,sq_sqrt hv.le]
    field_simp
    linarith only [hk]
  have h₂ : √(kinetic ψ*N)/(x^4*τ) ≤ √(volume L)*√(kinetic ψ)/x^2 := by
    rw [sqrt_mul hk,sqrt_N hn]
    field_simp
    exact mul_le_mul_of_nonneg_left ht (sqrt_nonneg _)
  rw [toll]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem variation_le (h : Tiny x) (he : Low ψ j x) (hn : (N:ℝ) = x^8*volume L)
    (ht : x^2 ≤ τ) :
    ((j:ℝ)+1)*(testNorm (x^4) (x^4) (margin x) coupling *
      (4000*toll ψ N (8*τ) (x^4*τ))) ≤ N/10^200 := by
  have hp := h.1
  have hτ : 0 < τ := lt_of_lt_of_le (by positivity) ht
  have hv := volume_pos L
  have hu := toll_pos ψ N (8*τ) (by positivity : 0 < x^4*τ)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (norm_le h) (mul_le_mul_of_nonneg_left (local_toll h hn ht ψ)
      (by norm_num)) (by positivity) (by positivity))
    (by positivity)).trans ?_
  rw [hn]
  apply le_trans (b:=16000*10^21*√(volume L)*(x^10*√(volume L)/10^450)/x^2)
  · refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left he.linear (by positivity)) (by positivity))
    exact le_of_eq (by ring)
  field_simp
  ring_nf
  rw [sq_sqrt hv.le]
  linarith only [hv]

theorem transverse_le (h : Tiny x) (he : Low ψ j x) (hn : (N:ℝ) = x^8*volume L)
    (hj : 4^j*start x ≤ 12) (ht : x^2 ≤ τ) (ht' : τ ≤ 1) :
    ((j:ℝ)+1)*(Fan.price (x^4) τ (margin x) coupling *
      (10^127*Glide.speed L N j (x^4) τ*
        (x^4*start x*√N+(√j+1)*√(kinetic ψ)))) ≤ N/10^175 := by
  have hp := h.1
  have hv := volume_pos L
  have ht₀ := h.start_pos
  rw [←mul_assoc (Fan.price ..)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (count_price h hn ht ht' j) (by positivity))
    (by positivity)).trans ?_
  refine le_trans (b:=10^143*√(volume L)/x^2*(x^10*√(volume L)/10^319)) ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost_factor h he hn hj)
      (by positivity))
    exact le_of_eq (by ring)
  rw [hn]
  field_simp
  ring_nf
  rw [sq_sqrt hv.le]
  linarith only [hv]

theorem expense_le (h : Tiny x) (he : Low ψ j x) (hn : (N:ℝ) = x^8*volume L)
    (hj : 4^j*start x ≤ 12) (ht : x^2 ≤ τ) (ht' : τ ≤ 1) :
    expense ψ N j (x^4) τ (start x) (margin x) coupling ≤
      N/100/((j:ℝ)+1) := by
  rw [le_div_iff₀ (by positivity),mul_comm,expense,mul_add]
  linarith only [variation_le h he hn ht,transverse_le h he hn hj ht ht',
    Nat.cast_nonneg (α:=ℝ) N]

theorem expense_sum (h : Tiny x) (he : Low ψ j x) (hn : (N:ℝ) = x^8*volume L)
    (hj : 4^j*start x ≤ 12) (hm : m ≤ j) (hc : Cover (x^2) m) :
    ∑ i : Fin m, expense ψ N j (x^4) (width (x^2) i) (start x) (margin x) coupling ≤
      N/100 := by
  refine (sum_le_sum (g:=fun _ => N/100/((j:ℝ)+1)) fun i _ =>
    expense_le h he hn hj (by linarith only [width_base hc.pos i,hc.pos]) (hc.top i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_div_assoc,
    div_le_iff₀ (by positivity),mul_comm (m:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [(Nat.cast_le.mpr hm : (m:ℝ) ≤ j)])
    (by positivity)

theorem hard_excludes (hψ : State .hard N ψ) (h : Tiny x)
    (hn : (N:ℝ) = x^8*volume L) (hl : 1 ≤ x^16*L)
    (hj : 3 ≤ 4^j*start x) (hj' : 4^j*start x ≤ 12) :
    x^20*volume L/(10^920*((j:ℝ)+1)^5) < kinetic ψ := by
  have hv := volume_pos L
  have hp := h.1
  have h₀ : 1 ≤ x^8*L :=
    hl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le h.one
      (by decide : 8 ≤ 16)) (Nat.cast_nonneg _))
  have p := parameters h hn h₀ hj
  have h₁ : (N:ℝ) ≤ start x*volume L := hn.le.trans
    (mul_le_mul_of_nonneg_right h.start_lower hv.le)
  obtain ⟨m,φ,hm,hc,_,hk,hg,hu⟩ := Fan.reduction hψ p h.narrow h₁ hj' h.gap (wide_grid h hj' hl)
  by_contra! he
  have hφ := low_of_energy h (hk.le.trans he)
  linarith only [hu,loss_le h hφ hn,fee_le h hφ hn hg,expense_sum h hφ hn hj' hm hc,
    hn,show 0 < x^8*volume L by positivity]

theorem finite (hψ : State .hard N ψ) (h : Tiny x)
    (hn : (N:ℝ) = x^8*volume L) (hl : 1 ≤ x^16*L) :
    x^20*volume L/(10^930*(ell (x^8))^5) < kinetic ψ := by
  have hp := h.1
  have hv := volume_pos L
  obtain ⟨j,hj,hj'⟩ := reach h
  refine lt_of_le_of_lt ?_ (hard_excludes hψ h hn hl hj hj')
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (stages h hj').1 5) (by positivity)).trans ?_
  have he : 0 < ell (x^8) := lt_of_lt_of_le zero_lt_one (ell_bounds h).1
  rw [mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end Octave
end Moat
