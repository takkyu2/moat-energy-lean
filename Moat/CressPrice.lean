module

public import Moat.CressAxis

/-! # Replace the optimizing Jacobian inside the diagonal sum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cress
open Contour LZ Tiles Ribbon Chords
open Shear hiding Arc
open Drift hiding step radial
variable {L : ℕ} [NeZero L] {K P v ζ : Site L} {o i : Bool}
    {x w α B p r t a b c d : ℝ} {q k m : Momentum}
set_option exponentiation.threshold 5000

open MeasureTheory Fiber
variable {e : Contour.Arc} {u : ℝ × ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑭" => Balsa.finite
local notation "𝑸" => Contour.arc e (Prod.fst u)
local notation "𝒕" => radialIndex w K
local notation "𝑯" => Hit x L (p^6) (1/p) w e u K
local notation "𝑶" => Loam.cut p w

open Balsa
variable {z : Quill.Size}
local notation "𝑺" => spin L o i
local notation "𝜎" => z.σ
local notation "𝒘" => z.w
local notation "𝓒" => Loam.cut p z.w
local notation "𝑹" => Lime.principal z.α z.e z.σ z.w
local notation "𝑾" => weight p z.w

def net (z : Quill.Size) (P v : Site L) :=
  Lime.direct z.σ P v - Lime.principal z.α z.e z.σ z.w P v

def value (z : Quill.Size) (p : ℝ) (o : Bool) (ζ v : Site L) :=
  weight p z.w o v ^ 2*net z (ζ-v) v

def drift (p : ℝ) (z : Quill.Size) := z.e*log (1/z.w)/(π*p^6)

omit [NeZero L] in
theorem drift_pos (s : Quill.Mesh L z) (p : ℝ) : 0 ≤ drift p z :=
  div_nonneg (mul_nonneg s.positive (log_nonneg ((one_le_div s.width).mpr s.tiny)))
    (by positivity)

theorem pointwise (s : Quill.Mesh L z) (hp : 0 < p) (hα : 8*z.α ≤ p^6)
    (hσ : 𝜎 ≤ p^6*𝒘) (hB : z.B*𝒘 ≤ z.totalWidth) (hb : 1/p ≤ z.B)
    (hh : height ζ ≤ 𝒘) (ho : jac o ζ ≤ z.θ/64) (v : Site L) :
    |value z p o ζ v - diag p 𝒘 o ζ v| ≤ drift p z := by
  by_cases hv : 𝓒 v
  · have hr := Flax.local_rate (P:=ζ-v) s hB hα hb hv
      (by rw [sub_add_cancel];exact hh) (by rw [sub_add_cancel];exact ho : jac o (ζ-v+v) ≤ z.θ/64)
    have hm : z.e*log (1/𝒘)/(π*jac o v) ≤ drift p z :=
      div_le_div_of_nonneg_left (mul_nonneg s.positive (log_nonneg ((one_le_div s.width).mpr s.tiny)))
        (by positivity) (mul_le_mul_of_nonneg_left (hv.1.1 o) pi_pos.le)
    rw [value,diag,net,Lime.direct_bare (pow_le_pow_left₀ s.narrow.le (hσ.trans hv.2) 2),
      ←mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg _),abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) (weight_bound hp 𝒘 o v)).trans (hr.trans hm)
  simp only [value,diag,weight,ite_eq_right hv,zero_pow (by decide : 2 ≠ 0),zero_mul,
    sub_zero,abs_zero]
  exact drift_pos s p

theorem averaged (s : Quill.Mesh L z) (hp : 0 < p) (hp' : p ≤ 1) (hα : 8*z.α ≤ p^6)
    (hσ : 𝜎 ≤ p^6*𝒘) (hB : z.B*𝒘 ≤ z.totalWidth) (hb : 1/p ≤ z.B)
    (hh : height ζ ≤ 𝒘) (ho : jac o ζ ≤ z.θ/64) :
    |normAvg 𝒘 (value z p o ζ) - normAvg 𝒘 (diag p 𝒘 o ζ)| ≤ 8/p*drift p z := by
  have hw := s.width
  have hv := volume_pos L
  have hl : 1 ≤ 1/p*𝒘*L := by
    rw [mul_assoc]
    exact s.fine.trans (le_mul_of_one_le_left (by positivity) ((one_le_div hp).mpr hp'))
  have hc := shell_card (by positivity : 0 ≤ 1/p*𝒘) hl
  have he : ∀ v ∈ (univ : Finset (Site L)), v ∉ shell L (1/p*𝒘) →
      value z p o ζ v - diag p 𝒘 o ζ v = 0 := by
    intro v _ hn
    have ht : ¬𝓒 v := fun h => hn (mem_shell.mpr h.1.2)
    simp [value,diag,weight,ht]
  rw [normAvg,normAvg,←sub_div,←sum_sub_distrib,←sum_subset (subset_univ _) he,
    abs_div,abs_of_pos (mul_pos hw hv)]
  refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun v _ => pointwise s hp hα hσ hB hb hh ho v)) (by positivity :
      0 ≤ 𝒘*𝑽)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (drift_pos s p))
    (by positivity : 0 ≤ 𝒘*𝑽)).trans_eq (by field_simp)

theorem result (s : Quill.Mesh L z) (hp : 0 < p) (hp' : p ≤ 1) (hα : 8*z.α ≤ p^6)
    (hσ : 𝜎 ≤ p^6*𝒘) (hB : z.B*𝒘 ≤ z.totalWidth) (hb : 1/p ≤ z.B)
    (hh : height ζ ≤ 𝒘) (ho : jac o ζ ≤ z.θ/64)
    (h : Scale x L (p^6) (1/p) 𝒘) (ht : z.θ/64 ≤ x^360) :
    |normAvg 𝒘 (value z p o ζ) - 2*B₁| ≤ 8/p*drift p z + (8*(x^6*π) + deficit p LZ.first) :=
  (abs_sub_le _ (normAvg 𝒘 (diag p 𝒘 o ζ)) _).trans
    (add_le_add (averaged s hp hp' hα hσ hB hb hh ho) (diagonal h hh (ho.trans ht)))

end Cress
end Moat
