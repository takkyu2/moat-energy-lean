module

public import Moat.AscentCut

/-! # The scattering range on the same mesh
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Ascent
open Contour
variable {R B : ℕ} {x z r K β τ δ M C I κ c χ d : ℝ}

open Tube Atlas

namespace Cuts
variable (q : Cuts r β K τ M C)
include q

theorem range :
    ∀ᶠ z : ℝ in atTop, ∀ {x R B}, Layout x z R B →
      Scatter.Range B r K (margin β) C τ (M*width x z) (inner x z) (outer z) ∧
      M*broad x z ≤ inner x z := by
  have ht := q.tol
  have ht' : 0 < 1-r := sub_pos.mpr q.lt
  have hM : 0 < M := zero_lt_one.trans_le q.big
  have hC : 0 < C := zero_lt_one.trans_le q.slope
  filter_upwards [eventually_price (a:=16) ht, eventually_price (a:=16) ht',
    eventually_price (a:=M) ht,eventually_price (a:=4*C) q.axis,
    eventually_price (a:=2*C^2) ht,eventually_ge_atTop (4:ℝ)] with z ha hb hm hc hd hz'
  intro x R B s
  have hz := s.zpos
  have hx := s.pos
  have hw := s.width_pos
  have hl : width x z ≤ inner x z := s.width_le.trans s.broad_le
  have hu : M*broad x z ≤ τ*inner x z := by
    unfold broad inner
    field_simp
    rw [mul_comm _ τ]
    exact (div_le_iff₀ (by positivity : 0 < z^12)).mp
      (s.toZone.decay hM.le hm (by decide))
  have hh := hw.trans_le hl
  refine ⟨⟨s.block,q.rho,q.lt,q.cut,q.axis,q.axis',q.slope,q.wide,ht,q.tol',q.trim,
    q.prec,by positivity,?_,?_,?_,?_,?_,?_⟩,hu.trans (mul_le_of_le_one_left hh.le
    (by linarith only [q.tol']))⟩
  · exact (mul_le_mul_of_nonneg_left s.width_le hM.le).trans hu
  · have hf := (s.fine ht' hb).trans (mul_le_mul_of_nonneg_left hl ht'.le)
    linarith only [hf,mul_pos ht' hh]
  · exact (s.fine ht ha).trans (mul_le_mul_of_nonneg_left hl ht.le)
  · unfold inner outer
    field_simp
    linarith only [s.toZone.gain₂ (by norm_num : (0:ℝ) ≤ 4)
      (show 4 ≤ 1*z by linarith) (by decide : 24 < 100)]
  · rw [outer,← mul_div_assoc,mul_one]
    exact s.toZone.decay (by positivity) hc (by decide)
  · rw [outer,← mul_div_assoc,mul_one]
    exact s.toZone.decay (by positivity) hd (by decide)

theorem logarithm :
    ∀ᶠ z : ℝ in atTop, ∀ {x}, Zone x z →
      r*z^4 ≤ 2*log (outer z/(4*inner x z)) ∧ 4*π ≤ r^4*z^4 := by
  filter_upwards [eventually_price (a:=48) (sub_pos.mpr q.lt),
    eventually_price (a:=4*π) (pow_pos q.rho 4)] with z ha hb
  intro x s
  have hx := s.pos
  have hz := s.zpos
  constructor
  · have h : 2*log (outer z/(4*inner x z)) = z^4-48*log z-2*log 4 := by
      rw [outer,inner,log_div (by positivity) (by positivity),
        log_div one_ne_zero (by positivity),log_one,log_pow,
        log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_pow,s.value,ell,one_div,log_inv,log_pow]
      ring
    have he := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ s.one (by decide : 2 ≤ 4))
      (sub_nonneg.mpr q.lt.le)
    rw [h]
    linarith only [he,mul_le_mul_of_nonneg_right ha hz.le,log_le_sub_one_of_pos hz,
      log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
  · exact (div_le_iff₀ (by positivity : 0 < z^4)).mp
      (s.decay (by positivity) hb (by decide))

end Cuts
end Ascent
end Moat
