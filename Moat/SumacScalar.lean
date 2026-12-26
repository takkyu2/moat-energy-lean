module

public import Moat.CradleBound

/-! # Keep all three exact diagonal coefficients in the cubic estimate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sumac
variable {r e : ℝ}
set_option maxHeartbeats 1700000

def lost (r D P Q F G H : ℝ) := 2*(D + (r*P + 2*r^2*F + 2*r*F + 6*r^2*(Q+G+H)))

def extra (r e A S D P Q F G H : ℝ) :=
  r*(2*r*e*S + (6*r^2/e)*(P+F+G) + (1/e*D+e*(2*(A+(r*S+F))))) +
  (lost r D P Q F G H + r^2*(4*F+(1/e*P+e*(4*S))) +
    r*(1/e*lost r D P Q F G H + e*(2*(A+(r*(4*S)+4*F)))))

theorem scalar (hr : 1 ≤ r) (hr' : r ≤ 2) (he : 0 < e) (he' : e ≤ 1)
    {A S D P Q F G H : ℝ} (ha : 0 ≤ A) (hs : 0 ≤ S) (hd : 0 ≤ D) (hp : 0 ≤ P)
    (hq : 0 ≤ Q) (hf : 0 ≤ F) (hg : 0 ≤ G) (hh : 0 ≤ H) :
    extra r e A S D P Q F G H ≤ 128*e*(A+S) + (512/e)*(D+P+Q+F+G+H) := by
  have hr₀ := zero_lt_one.trans_le hr
  refine le_trans (b:=extra 2 e A S D P Q F G H) ?_ ?_
  · unfold extra lost
    gcongr
  have h₁ := (one_le_div he).mpr he'
  have h (x : ℝ) (hx : 0 ≤ x) : x ≤ 1/e*x := le_mul_of_one_le_left hx h₁
  have he₁ := mul_le_of_le_one_left hf he'
  have hs₀ := mul_nonneg he.le hs
  have ha₀ := mul_nonneg he.le ha
  unfold extra lost
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [ha₀,hs₀,he₁,hd,hp,hq,hf,hg,hh,h D hd,h P hp,h Q hq,h F hf,h G hg,h H hh]

set_option maxHeartbeats 1200000 in
theorem combine (r e U V M A S D P Q F G H : ℝ) :
    r*(U+(r*V+2*r^2*M+2*r*e*S+(6*r^2/e)*(P+F+G))+
        (1/e*D+e*(2*(A+(r*S+F))))) +
      (lost r D P Q F G H + r^2*(V+r*(4*M)+4*F+(1/e*P+e*(4*S))) +
        r*(1/e*lost r D P Q F G H+e*(2*(A+(r*(4*S)+4*F))))) =
      r*U + 2*r^2*V + 6*r^3*M + extra r e A S D P Q F G H := by
  unfold extra
  ring

end Sumac
end Moat
