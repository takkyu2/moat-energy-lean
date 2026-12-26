module

public import Moat.LilacPrice

/-! # First-order polynomial expansion of the signed finite price
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Acorn
open Moat.Ruler Moat.Dilute
variable {a ξ x y t w K A B I c d m n p v u : ℝ}
local notation "𝑰" => Contour.phaseI
local notation "𝓐" => Lilac.addition a ξ
local notation "𝓑" => (Lupin.limit + ξ)
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝜀" => (32*𝒆+y^(-4:ℤ))
local notation "𝒓" => (1+𝒆)
set_option exponentiation.threshold 6000

def quotient (I A B t : ℝ) :=
  let J := ∑ i ∈ Finset.range 9, (1+t^4)^i
  (A + t^3*J*(I/2+A*t))*((1+10*t^4)/2) + (5*I/2+1)*t^3 + (1+t^4)^2*B

def total (I A B t : ℝ) :=
  (1+t^4)^9*(I/2+A*t)*((1+10*t^4)/2) + t^4 + (1+t^4)^2*(B*t)

def delta (I A B K t : ℝ) :=
  I/4*K + quotient I A B t*(1/I+K*t) + (32*t^3+t)*(1-(32*t^4+t^2))

theorem polynomial (I A B t : ℝ) :
    total I A B t = I/4 + t*quotient I A B t := by
  let J := ∑ i ∈ Finset.range 9, (1+t^4)^i
  have he : (1+t^4)^9 = 1+J*t^4 := by
    have h := geom_sum_mul (1+t^4) 9
    rw [add_sub_cancel_left] at h
    unfold J;linarith only [h]
  rw [total,he,quotient]
  change (1+J*t^4)*(I/2+A*t)*_ + _ + _ = _
  ring

theorem identity (hI : 0 < I) (A B K t : ℝ) :
    total I A B t * (1/I+K*t) - (1/2-(32*t^4+t^2))^2 =
      t*delta I A B K t := by
  rw [polynomial,delta]
  field_simp
  ring

theorem delta_cont (I A B K : ℝ) : Continuous (fun t => delta I A B K t) := by
  unfold delta quotient
  fun_prop

theorem sign (hI : 0 < I) (h : K < -4*(A/2+B)/I^2) : delta I A B K 0 < 0 := by
  simp [delta,quotient]
  rw [lt_div_iff₀ (by positivity)] at h
  field_simp
  linarith only [h]

end Acorn
end Moat
