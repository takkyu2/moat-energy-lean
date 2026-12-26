module

public import Moat.Valve

/-! # A sharp tangent bound after lowering one particle
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Valve
open LocalTest Guard Moat.Dual
variable {X I J H : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype H]
    {a b c t : ℝ} {f g : X → ℂ} {F : I → X → ℂ} {G : J → X → ℂ}
    {φ ψ : Wave X}

def pull (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :=
  ∑ i, response F ha (lower (F i) v)

def out (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) (i : I) :=
  resolve F ha (lower (F i) v)

def together (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :=
  ∑ i, raise (F i) (out F ha v i)

theorem pull_eq (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    pull F ha v = (⟪together F ha v,v⟫_ℂ).re := by
  simp only [together,sum_inner,Complex.re_sum,raise_adj,pull,response,out]

theorem pull_mass (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    pull F ha v = a*(∑ i, ‖out F ha v i‖^2) + ∑ i, localMass F (out F ha v i) := by
  simp only [pull,response_eq,charge,sum_add_distrib,←mul_sum,out]

theorem created (F : I → X → ℂ) (v : I → Wave X) :
    ‖∑ i, raise (F i) (v i)‖^2 ≤ trace F * ∑ i, ‖v i‖^2 + ∑ i, localMass F (v i) := by
  rw [create]
  refine add_le_add (trace_gram ..) (diagonal _ (fun i j => ‖lower (F j) (v i)‖^2) ?_)
  intro i j
  have h := (Complex.re_le_norm (⟪lower (F j) (v i),lower (F i) (v j)⟫_ℂ)).trans
    (norm_inner_le_norm ..)
  linarith only [h,sq_nonneg (‖lower (F j) (v i)‖-‖lower (F i) (v j)‖)]

theorem pulled (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    ‖together F ha v‖^2 + (a-trace F)*(∑ i, ‖out F ha v i‖^2) ≤ pull F ha v := by
  rw [pull_mass]
  unfold together
  linarith only [created F (out F ha v)]

theorem portion (ht : trace F ≤ a) (ha : 0 < a) (v : Wave X) :
    pull F ha v ≤ ‖v‖^2 := by
  have hp := pulled F ha v
  have hb := mul_nonneg (sub_nonneg.mpr ht) (sum_nonneg (s:=univ) fun i _ =>
    sq_nonneg ‖out F ha v i‖)
  have hh := (Complex.re_le_norm (⟪together F ha v,v⟫_ℂ)).trans (norm_inner_le_norm ..)
  linarith only [hp,hb,hh,pull_eq F ha v,sq_nonneg (‖together F ha v‖-‖v‖)]

theorem tangent (ht : trace F ≤ a) (ha : 0 < a) (v : Wave X) :
    4*a*pull F ha v ≤ (a+4*trace F)*‖v‖^2 + localMass F v := by
  have hh := mul_le_mul_of_nonneg_left (real_part (together F ha v) v) ha.le
  rw [← pull_eq] at hh
  have hn : a*(∑ i, ‖out F ha v i‖^2) ≤ ‖v‖^2 :=
    (le_add_of_nonneg_right (sum_nonneg (s:=univ) fun i _ =>
      mass_nonneg F (out F ha v i))).trans ((pull_mass F ha v).symm.le.trans (portion ht ha v))
  have he : 4*a*pull F ha v ≤ 4*a^2*(∑ i, ‖out F ha v i‖^2) + localMass F v := by
    rw [pull,mul_sum,mul_sum,localMass,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hi := real_part ((a:ℂ) • out F ha v i) (lower (F i) v)
    rw [inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,norm_smul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,mul_pow] at hi
    unfold response
    simpa only [out,mul_assoc] using hi
  linarith only [hh,he,mul_le_mul_of_nonneg_left hn (trace_nonneg F),
    mul_le_mul_of_nonneg_left (pulled F ha v) ha.le]

end Valve
end Moat
