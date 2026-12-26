module

public import Moat.SkeinPhysical
public import Moat.SkeinDispersion
public import Moat.PairLogDual

/-! # The physical dispersion acts diagonally on both creation channels
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Skein

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

open Moat.Chords
variable {X J : Type} [Fintype X] [Fintype J] {H : Site L → X → ℂ}
    {F : Site L → Site L → Wave X} {V : Site L → Site L → Site L → Wave X}
    {A : Symbol L I} {C : Symbol L J} {U : Input L I (Wave X)} {T : Input L J (Wave X)}
    {r e D σ : ℝ}

def shiftF (F : Site L → Site L → E) (k p : Site L) :=
  (g (momentum k):ℂ) • F k p

def shiftV (V : Site L → Site L → Site L → E) (k p q : Site L) :=
  (g (momentum k):ℂ) • V k p q

theorem first_build (hf : build A U = pad F) :
    build (dispersive first A) U = pad (shiftF F) := by
  funext w
  rw [dispersive_build,hf]
  simp only [pad,first,shiftF,smul_comm (g (momentum _):ℂ)]

theorem last_build (hv : build C T = bulk V) :
    build (dispersive last C) T = bulk (shiftV V) := by
  funext w
  rw [dispersive_build,hv]
  rfl

theorem shifted (H : Site L → X → ℂ) (F : Site L → Site L → Wave X)
    (V : Site L → Site L → Site L → Wave X) (k : Site L) :
    combined H (shiftF F) (shiftV V) k = (g (momentum k):ℂ) • combined H F V k := by
  simp only [combined,sumPut,shiftF,shiftV,map_smul,map_sum,map_add,smul_sum,smul_add]

theorem split (a : ℝ) (H : Site L → X → ℂ) (F : Site L → Site L → Wave X)
    (V : Site L → Site L → Site L → Wave X) :
    PairLog.expense a (combined H F V) =
      (∑ k, ‖combined H F V k‖^2)+a*∑ k, ‖combined H (shiftF F) (shiftV V) k‖^2 := by
  simp only [PairLog.expense,shifted,norm_smul,Complex.norm_real,Real.norm_eq_abs,height,
    mul_pow,add_mul,one_mul,mul_assoc,mul_sum,sum_add_distrib]

def directPrice (a : ℝ) (F : Site L → Site L → E) :=
  ∑ k, ∑ p, (1+a*height k^2)*‖F k p‖^2

theorem direct_price (a : ℝ) (F : Site L → Site L → E) :
    directPrice a F = singleSum F + a*singleSum (shiftF F) := by
  simp only [directPrice,singleSum,shiftF,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    height,mul_pow,add_mul,one_mul,mul_assoc,mul_sum,sum_add_distrib]

theorem triple_price (a σ : ℝ) (G : Site L → Site L → Site L → E) :
    PairLog.weighted a σ G =
      2*(tripleSum (PairLog.coefficient σ G)+a*tripleSum (shiftV (PairLog.coefficient σ G))) := by
  simp only [PairLog.weighted,PairLog.total,tripleSum,shiftV,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,height,mul_pow,add_mul,one_mul,mul_assoc,mul_sum,sum_add_distrib,mul_add]

end Skein
end Moat
