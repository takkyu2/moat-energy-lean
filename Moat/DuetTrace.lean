module

public import Moat.DuetMoments

/-! # The one-body residue of the contact is an exact marginal discrepancy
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

def marginal (T : Kernel B) (q : Site B) := ∑ p, T p q

def residual (t : ℝ) (f : Site B → ℝ) (T : Kernel B) (q : Site B) :=
  marginal T q - 2*t*f q

theorem contracted (Q : Site B) (T : Kernel B) (x q : Site B) :
    spread (fun p => joint Q T x p q) x =
      phase (-q) x * mix Q x (marginal T q) (marginal T (-q)) := by
  have he (p : Site B) : phase p x * joint Q T x p q =
      phase (-q) x * mix Q x (T p q) (T (-p) (-q)) := by
    rw [factor,←mul_assoc,←add_left,show p + -(p+q) = -q by abel]
  have hn : ∑ p, T (-p) (-q) = ∑ p, T p (-q) :=
    Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl
  rw [spread]
  simp only [he,←mul_sum,mix,sum_add_distrib,←Complex.ofReal_sum,hn,marginal]

theorem trace (hf : ∀ p, f (-p) = f p) (Q : Site B) (T : Kernel B) (t : ℝ) (x : Site B) :
    three Q T x x + (2*tone Q t x) • two f x = spread (fun q =>
      phase (-q) x * mix Q x (residual t f T q) (residual t f T (-q))) := by
  funext z
  simp only [Pi.add_apply,Pi.smul_apply,three,canvas,two,spread,smul_eq_mul,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  have he := contracted Q T x q
  rw [spread] at he
  rw [←mul_sum,he,strip,residual,residual,hf]
  simp only [tone,mix,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem trace_norm (h : Axis Q) (hf : ∀ p, f (-p) = f p) (T : Kernel B) (t : ℝ) (x : Site B) :
    weight (three Q T x x + (2*tone Q t x) • two f x) = first (residual t f T) := by
  rw [trace hf,mass,first]
  have hn : ∑ q, residual t f T (-q)^2 = ∑ q, residual t f T q^2 :=
    Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl
  simp only [norm_mul,phase_norm,one_mul,mix_norm h,←sum_div,sum_add_distrib,hn]
  ring

end Duet
end Moat
