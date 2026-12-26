module

public import Moat.Duet
public import Moat.Band

/-! # Fourier sums with coefficients normalized as finite masses
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Duet
open Moat.Graft
variable {B : ℕ} [NeZero B] {Q p q x : Site B} {a b c d t n : ℝ}
    {f : Site B → ℝ} {T : Site B → Site B → ℝ}

def spread (v : Site B → ℂ) (x : Site B) := ∑ p, phase p x * v p

def canvas (v : Pair (Site B)) (y z : Site B) :=
  spread (fun q => spread (fun p => v p q) y) z

theorem mass (v : Site B → ℂ) :
    weight (spread v) = volume B * ∑ p, ‖v p‖^2 := by
  have he : spread v = synth (fun k => (B:ℂ) * v k) := by
    funext x
    refine sum_congr rfl fun p _ => ?_
    rw [smul_eq_mul,plane]
    have hb : (B:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne B
    field_simp
  rw [weight,he,synth_parseval]
  simp only [norm_mul,Complex.norm_natCast,mul_pow,volume,Finset.mul_sum]

theorem area (v : Pair (Site B)) :
    square (canvas v) = (volume B)^2 * ∑ q, ∑ p, ‖v p q‖^2 := by
  have he (y : Site B) : weight (canvas v y) =
      volume B * ∑ q, ‖spread (fun p => v p q) y‖^2 := mass _
  rw [square]
  simp_rw [he]
  rw [←mul_sum,sum_comm,sq,mul_assoc]
  apply congrArg ((volume B) * ·)
  rw [mul_sum]
  exact sum_congr rfl fun q _ => mass (fun p => v p q)

theorem spread_stencil (v : Pair (Site B)) (x y : Site B) :
    stencil (fun x => spread (v x)) x y = spread (stencil v x) y := by
  simp only [spread,stencil,smul_eq_mul,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
    ←sum_add_distrib,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun p _ => by ring

theorem canvas_stencil (v : Triple (Site B)) (x : Site B) :
    stencil (fun x => canvas (v x)) x = canvas (stencil v x) := by
  funext y z
  change stencil (fun x => spread (fun q => spread (fun p => v x p q) y)) x z = _
  rw [spread_stencil]
  unfold canvas
  congr 1
  funext q
  exact spread_stencil (fun x p => v x p q) x y

end Duet
end Moat
