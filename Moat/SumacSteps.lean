module

public import Moat.SumacInner
public import Moat.SumacJoined
public import Moat.SumacRemain

/-! # Normal ordering the outermost creator
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sumac
open Moat.Cradle
variable {X I : Type} [Fintype X] [Fintype I] {H : I → X → ℂ}
    {w : I → ℝ} {r e : ℝ} {f : I → Wave X} {V : I → I → Wave X}
    {T : I → I → I → Wave X}

set_option maxHeartbeats 900000
local notation "𝑴" => amount T
local notation "𝑺" => surface w T
local notation "𝑨" => front w V
local notation "𝑫" => net w (drift H f)
local notation "𝑭" => first H w T
local notation "𝑮" => second H w T
local notation "𝑯" => third H w T
local notation "𝑷" => mid H w V
local notation "𝑸" => back H w V
local notation "𝜌" => (1/e)
local notation "𝑹" => rest H f V T
local notation "𝑼" => joined H V T
local notation "𝑾" => joined H V (double T)


theorem size_le (hH : Canon H r) (hr : 1 ≤ r) (hw : ∀ i, 1 ≤ w i)
    (he : 0 < e) (he' : e ≤ 1) :
    size (pack H f V T) ≤
      size f + (r*Cradle.mass V + 2*r^2*𝑴 + 2*r*e*𝑺 + (6*r^2/e)*(𝑷+𝑭+𝑮)) +
        (𝜌*𝑫 + e*(2*(𝑨+(r*𝑺+𝑭)))) := by
  have ht : size (pack H f V T) = size f +
      (∑ i, ‖Cradle.test H (V i) (T i)‖^2) + 2*mix (drift H f) 𝑼 := by
    simp only [size,pack,norm_add_sq (𝕜:=ℂ),Cradle.test,Cradle.form,inner_sum,←lower_adj,
      show ∀ z : ℂ, RCLike.re z = z.re from fun z => rfl,Complex.re_sum,mix,drift,sum_add_distrib,
      ←mul_sum,joined,raised,pile]
    ring
  rw [ht]
  exact add_le_add (add_le_add le_rfl (square_sum hH hr hw he he'))
    ((mix_cost hw he _ _).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (front_le hH (zero_le_one.trans hr) hw) he.le)))

theorem end_le (hH : Canon H r) (hr : 1 ≤ r) (hw : ∀ i, 1 ≤ w i)
    (he : 0 < e) (hT : Sym T) :
    swap (drift H (pack H f V T)) ≤
      let b := 2*(𝑫 + (r*𝑷 + 2*r^2*𝑭 + 2*r*𝑭 + 6*r^2*(𝑸+𝑮+𝑯)))
      b + r^2*(Cradle.mass V + r*(4*𝑴) + 4*𝑭 + (𝜌*𝑷 + e*(4*𝑺))) +
        r*(𝜌*b + e*(2*(𝑨+(r*(4*𝑺)+4*𝑭)))) := by
  have hr₀ := zero_le_one.trans hr
  have hx := front_le (V:=V) (T:=double T) hH hr₀ hw
  obtain ⟨-,h₁,h₂⟩ := scale H w T
  rw [h₁,h₂] at hx
  have hb := remainder (f:=f) (V:=V) (T:=T) hH hr hw
  rw [Sumac.commute hH hT]
  exact (Cradle.second hr₀ hw he _ _).trans (add_le_add
    (add_le_add hb (mul_le_mul_of_nonneg_left (mass_le hH hw he) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
      (mul_le_mul_of_nonneg_left hx he.le)) hr₀))

end Sumac
end Moat
