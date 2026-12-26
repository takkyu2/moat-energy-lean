module

public import Moat.MintPrice

/-! # Scaling the endpoint error at the physical width
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mint
variable {τ β R a w : ℝ}

theorem monotone {W V X U Y W' V' X' U' Y' : ℝ}
    (ht : 0 < τ) (hb : 0 < β) (ha : 0 ≤ a) (hW : W ≤ W') (hV : V ≤ V')
    (hX : X ≤ X') (hU : U ≤ U') (hY : Y ≤ Y') :
    penalty τ β R a W V X U Y ≤ penalty τ β R a W' V' X' U' Y' := by
  unfold penalty
  gcongr

def rate (C : ℝ) := 36*(8*C)^2*(32*C)^2

def front (C τ b l : ℝ) := 2*τ*rate C*b + 2*(1/τ)*rate C*l

def side (C τ a w D e g : ℝ) :=
  4*τ*(32*(32*C))*D + (1+3/τ)*(32*(32*C))*e +
  2*(1/τ)*rate C*g + (1/τ*rate C+a)*w*D

set_option maxHeartbeats 500000 in
theorem scale (hw : 0 < w) (ht : 0 < τ) (C a D e g b l H J : ℝ) :
    penalty τ (w/(32*C)) (8*(C*w)) a (D*(w*H)) (D*(w*H))
      (e*(w*H)) (b*J) (g*H+l*J) =
    front C τ b l * J + side C τ a w D e g * H := by
  have hd : 32/(w/(32*C)) = (32*(32*C))/w := by rw [div_div_eq_mul_div]
  have he : 36*(8*(C*w))^2/(w/(32*C))^2 = rate C := by
    rw [div_pow,div_div_eq_mul_div,rate]
    field_simp
  rw [penalty,hd,he,front,side]
  generalize rate C = r
  simp only [div_mul_eq_mul_div]
  field_simp
  ring

end Mint
end Moat
