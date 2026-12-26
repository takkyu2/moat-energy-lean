module

public import Moat.FourLegTrace

/-! # Exact cancellation of the two carrier signs on the diagonal
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace FourLeg
open Graft
variable {L : ℕ} [NeZero L] {Q P k l p q x y z u : Site L}
    {t a b c d ε : ℝ} {T U : Duet.Kernel L} {f : Site L → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
variable {A B F G : Array4 L ℝ} {V W : Array4 L ℂ}
variable {R : Type} [AddCommMonoid R]
def plus (T : Duet.Kernel L) (p q : Site L) := 2*(T p q + Duet.mirror T p q)
def minus (T : Duet.Kernel L) (p q : Site L) := 2*(T p q - Duet.mirror T p q)

theorem conj_sq : conj Duet.coeff ^ 2 = Complex.I/2 := by
  rw [←map_pow,Duet.coeff_sq,map_div₀,map_ofNat];simp

theorem coef_prod : Duet.coeff * conj Duet.coeff = 1/2 := by
  rw [Complex.mul_conj]
  norm_num [Duet.coeff,Complex.normSq_apply,Complex.div_ofNat_re,Complex.div_ofNat_im]

theorem diagonal (h : Duet.Axis Q) (x p q : Site L) (t : ℝ) (T : Duet.Kernel L) :
    mix t (Duet.amplitude (Q+Q) (minus T) x p q) (Duet.amplitude 0 (plus T) x p q) =
      -(2 * Duet.tone Q t x) * Duet.joint Q T x p q := by
  have h₁ : phase Q x * phase (Q-p-q) x = phase (Q+Q-p-q) x := by
    rw [←Duet.add_left,show Q+(Q-p-q)=Q+Q-p-q by abel]
  have h₂ : phase (-Q) x * phase (-Q-p-q) x = phase (Q+Q-p-q) x := by
    rw [←Duet.add_left,show -Q+(-Q-p-q) = -(Q+Q)-p-q by abel,h.2]
  have h₃ : phase Q x * phase (-Q-p-q) x = phase (0-p-q) x := by
    rw [←Duet.add_left,show Q+(-Q-p-q) = 0-p-q by abel]
  have h₄ : phase (-Q) x * phase (Q-p-q) x = phase (0-p-q) x := by
    rw [←Duet.add_left,show -Q+(Q-p-q) = 0-p-q by abel]
  rw [Duet.joint,Duet.tone,Duet.mix,Duet.ray,map_mul,←Duet.neg_left]
  simp only [mix,Duet.amplitude,minus,plus,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_sub,Complex.ofReal_ofNat]
  have he :
      -(2*((Duet.coeff*phase Q x)*t+(conj Duet.coeff*phase (-Q) x)*t))*
        (Duet.coeff*(T p q*phase (Q-p-q) x)+conj Duet.coeff*(Duet.mirror T p q*phase (-Q-p-q) x)) =
      -2*(t:ℂ)*(Duet.coeff^2 * (phase Q x * phase (Q-p-q) x) * T p q +
        conj Duet.coeff^2 * (phase (-Q) x * phase (-Q-p-q) x) * Duet.mirror T p q +
        (Duet.coeff * conj Duet.coeff) * ((phase Q x * phase (-Q-p-q) x)*Duet.mirror T p q +
          (phase (-Q) x * phase (Q-p-q) x)*T p q)) := by ring
  rw [he,h₁,h₂,h₃,h₄,Duet.coeff_sq,conj_sq,coef_prod]
  ring

theorem cancel (h : Duet.Axis Q) (t : ℝ) (T : Duet.Kernel L) (x : Site L) :
    duet Q t (minus T) (plus T) x = -(2*Duet.tone Q t x) • Duet.three Q T x := by
  rw [duet_eq]
  funext y z
  simp only [Duet.three,Duet.canvas,Duet.spread,diagonal h,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end FourLeg
end Moat
