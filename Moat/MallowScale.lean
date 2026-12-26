module

public import Moat.HempThird
public import Moat.AloeResult
public import Moat.PecanResult

/-! # Scaling the signed recoil energy against the pre-existing trimer estimate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mallow

def rate (D R a τ p η : ℝ) := Pecan.rate D τ p η + Aloe.rate (16*R) a τ p

def extra (D R a τ ε x w δ₀ τ₀ : ℝ) := Poppy.loss D ε x +
  Cotton.delta a τ*(4*Cumin.loss D R δ₀ τ₀) +
  Cotton.small a τ (16*R*w)*Hemp.constant D

def side (φ : Momentum → ℝ) (D R τ p d ε x r a w ν μ δ₀ τ₀ : ℝ) :=
  Pecan.side φ D τ p d ε x r a w ν μ + Aloe.side (16*R) a τ p D ε ν μ +
  extra D R a τ ε x w δ₀ τ₀/8

theorem reduce {W U E F Q A B J K L R G T n V w I X Y c d b i : ℝ}
    (hn : 0 < n) (hv : 0 < V)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : F ≤ (L+R)*J+U+T*(w/n*V))
    (h₂ : A+B ≤ ((4*n)^2*(V^2/2)) * (K*J+G*(w/n*V)))
    (h₃ : E ≤ b*(w*V^2*(n*V))) (h₄ : I ≤ i*(w*V^2*(n*V)))
    (h₅ : Q ≤ (X+Y)*(w*V^2*(n*V)))
    (h₆ : (4*n)^2*(V^2/2)*(W-F) ≤ Q+c*E+d*I+A+B) :
    W ≤ (L+(R+K))*J+U+(T+G+(Y+c*b+d*i)/8+X/8)*(w/n*V) := by
  have hm : w*V^2*(n*V) = ((4*n)^2*(V^2/2)) * (w/n*V) / 8 := by
    field_simp
    ring
  rw [hm] at h₃ h₄ h₅
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (4*n)^2*(V^2/2))
  linarith only [mul_le_mul_of_nonneg_left h₁
    (by positivity : (0:ℝ) ≤ (4*n)^2*(V^2/2)),h₂,
    mul_le_mul_of_nonneg_left h₃ hc,mul_le_mul_of_nonneg_left h₄ hd,h₅,h₆]

end Mallow
end Moat
