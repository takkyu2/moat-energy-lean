module

public import Moat.FourLegWave

/-! # Orthogonal zero and double-tip momentum modes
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
def mix (t : ℝ) (v w : ℂ) := (t:ℂ)/2 * (Complex.I*v-w)

theorem norm_mix (h : Duet.Axis Q) (x p : Site L) (t a b : ℝ) :
    ‖mix t (a * phase (Q+Q+p) x) (b * phase p x)‖^2 =
      t^2/4 * (a^2+b^2) := by
  have he : (phase (Q+Q) x).im = 0 := Complex.conj_eq_iff_im.mp (by rw [←Duet.neg_left,h.2])
  have hh : (phase (Q+Q) x).re^2 = 1 := by
    have hr := Complex.normSq_eq_norm_sq (phase (Q+Q) x)
    rw [phase_norm,Complex.normSq_apply,he] at hr
    linarith only [hr]
  rw [mix,Duet.add_left (Q+Q),show Complex.I*((a:ℂ)*(phase (Q+Q) x * phase p x)) - (b:ℂ)*phase p x =
    (Complex.I*(a*phase (Q+Q) x)-b)*phase p x by ring,
    norm_mul,norm_mul,phase_norm,mul_one,mul_pow,Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,he,
    Complex.div_ofNat_re,Complex.div_ofNat_im]
  linear_combination t^2*a^2/4 * hh

theorem mix_rest (h : Duet.Axis Q) (x l p q : Site L) (t a b : ℝ) :
    ‖mix t (a * phase (rest (Q+Q) l p q) x) (b * phase (rest 0 l p q) x)‖^2 =
      t^2/4 * (a^2+b^2) := by
  rw [show rest (Q+Q) l p q = Q+Q+rest 0 l p q by unfold rest;abel]
  exact norm_mix h x _ t a b

end FourLeg
end Moat
