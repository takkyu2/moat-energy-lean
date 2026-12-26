module

public import Moat.CradleTail

/-! # Both creation degrees with their exact contraction coefficients
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cradle

variable {X I : Type} [Fintype X] [Fintype I] {H : I → X → ℂ}
    {w : I → ℝ} {r e : ℝ}

def pile (H : I → X → ℂ) (f : I → Wave X) (V : I → I → Wave X) (i : I) :=
  f i + form H (V i)

def test (H : I → X → ℂ) (f : I → Wave X) (V : I → I → Wave X) :=
  form H (pile H f V)

theorem commute (hH : Canon H r) (f : I → Wave X) (V : I → I → Wave X) :
    drift H (pile H f V) = fun i j => rem H f V i j + (r:ℂ) • V i j := by
  funext i j
  rw [drift,pile,map_add,pull hH,←add_assoc]
  rfl

theorem price (hH : Canon H r) (hw : ∀ i, 1 ≤ w i) (he : 0 < e)
    (f : I → Wave X) (V : I → I → Wave X) :
    size (pile H f V) ≤ size f + r*mass V + mid H w V +
      ((1/e)*net w (drift H f) + e*front w V) := by
  have hp (i : I) : 0 < w i := zero_lt_one.trans_le (hw i)
  have hd : size (pile H f V) = size f + (∑ i, ‖form H (V i)‖^2) +
      2*mix (drift H f) V := by
    simp only [size,pile,norm_add_sq (𝕜:=ℂ),form,inner_sum,←lower_adj,
      show ∀ z : ℂ, RCLike.re z = z.re from fun z => rfl,Complex.re_sum,mix,drift,sum_add_distrib,←mul_sum]
    ring
  have hs := sum_le_sum (s:=univ) fun i _ => one hH hp (V i)
  rw [sum_add_distrib,←mul_sum] at hs
  rw [hd,add_assoc (size f) (r*mass V)]
  exact add_le_add (add_le_add le_rfl (hs.trans (add_le_add le_rfl (row_le hw H V))))
    (mix_cost hw he _ _)

theorem priced (hH : Canon H r) (hr : 0 ≤ r) (hw : ∀ i, 1 ≤ w i) (he : 0 < e)
    (f : I → Wave X) (V : I → I → Wave X) :
    ‖test H f V‖^2 ≤
      r*(size f + r*mass V + mid H w V + ((1/e)*net w (drift H f) + e*front w V)) +
      (net w (rem H f V) + r^2*mass V + r*((1/e)*net w (rem H f V) + e*front w V)) := by
  rw [test,expand hH,commute hH]
  exact add_le_add (mul_le_mul_of_nonneg_left (price hH hw he f V) hr)
    (second hr hw he _ _)

end Cradle
end Moat
