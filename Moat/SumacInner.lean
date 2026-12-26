module

public import Moat.SumacWeights

/-! # Preserving the diagonal price in the inner two degrees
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


theorem square_sum (hH : Canon H r) (hr : 1 ≤ r) (hw : ∀ i, 1 ≤ w i)
    (he : 0 < e) (he' : e ≤ 1) :
    ∑ i, ‖Cradle.test H (V i) (T i)‖^2 ≤
      r*Cradle.mass V + 2*r^2*𝑴 + 2*r*e*𝑺 + (6*r^2/e)*(𝑷+𝑭+𝑮) := by
  have hr₀ := zero_lt_one.trans_le hr
  obtain ⟨hf,hm,hb⟩ := dominate hw H T
  have hh := sum_le_sum (s:=univ) fun i _ =>
    Cradle.bound hH hr hw he he' (V i) (T i)
  simp only [Cradle.error,sum_add_distrib,←mul_sum] at hh
  exact hh.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hf (by positivity)))
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (row_le hw H V) hm) hb)
      (by positivity)))

theorem pile_sum (hH : Canon H r) (hw : ∀ i, 1 ≤ w i) (he : 0 < e) :
    Cradle.mass 𝑼 ≤ Cradle.mass V + r*𝑴 + 𝑭 + (𝜌*𝑷 + e*𝑺) := by
  obtain ⟨hf,hm,_⟩ := dominate hw H T
  have hh := sum_le_sum (s:=univ) fun i _ =>
    Cradle.price hH hw he (V i) (T i)
  simp only [sum_add_distrib,←mul_sum] at hh
  exact hh.trans (add_le_add (add_le_add le_rfl hm)
    (add_le_add (mul_le_mul_of_nonneg_left (row_le hw H V) (by positivity))
      (mul_le_mul_of_nonneg_left hf he.le)))

theorem scale (H : I → X → ℂ) (w : I → ℝ) (T : I → I → I → Wave X) :
    amount (double T) = 4*amount T ∧ surface w (double T) = 4*surface w T ∧
      first H w (double T) = 4*first H w T := by
  simp only [amount,Cradle.mass,Cradle.size,surface,first,front,slice,double,map_smul,
    norm_smul,Complex.norm_ofNat,mul_pow,mul_sum]
  refine ⟨sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_,
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_,
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => ?_⟩ <;> ring

theorem mass_le (hH : Canon H r) (hw : ∀ i, 1 ≤ w i) (he : 0 < e) :
    Cradle.mass 𝑾 ≤ Cradle.mass V + r*(4*𝑴) + 4*𝑭 + (𝜌*𝑷 + e*(4*𝑺)) := by
  have hh := pile_sum (V:=V) (T:=double T) hH hw he
  obtain ⟨h₁,h₂,h₃⟩ := scale H w T
  rwa [h₁,h₂,h₃] at hh

end Sumac
end Moat
