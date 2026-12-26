module

public import Moat.GuardLeak

/-! # Real scaling, trace and the matrix element of a weighted pair
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Guard
open Moat.Dual Moat.LocalTest Moat.Record
variable {X I : Type} [Fintype X] [Fintype I] {f z : X → ℂ} {G : I → X → ℂ} {a b : ℝ}


def scale (r : ℝ) (f : X → ℂ) (x : X) := (r:ℂ)*f x

theorem lower_scale (r : ℝ) (f : X → ℂ) (ψ : Wave X) :
    lower (scale r f) ψ = (r:ℂ) • lower f ψ := by
  simp only [lower_apply,scale,smul_sum,smul_smul]

theorem raise_scale (r : ℝ) (f : X → ℂ) (ψ : Wave X) :
    raise (scale r f) ψ = (r:ℂ) • raise f ψ := by
  simp only [raise_apply,scale,smul_sum,smul_smul,map_mul,Complex.conj_ofReal]

theorem overlap_scale (r : ℝ) (f z : X → ℂ) :
    overlap (scale r f) z = (r:ℂ)*overlap f z := by
  simp only [overlap,scale,mul_assoc,mul_sum]

theorem weight_scale (r : ℝ) (f : X → ℂ) :
    weight (scale r f) = r^2*weight f := by
  simp only [weight,scale,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_sum]

def list (b : ℝ) (K : I → ℝ) (G : I → X → ℂ) (i : I) :=
  scale (b*√|K i|) (G i)

theorem list_mass (b : ℝ) (K : I → ℝ) (G : I → X → ℂ) (φ : Wave X) :
    localMass (list b K G) φ = b^2 * ∑ i, |K i| * ‖lower (G i) φ‖^2 := by
  simp only [localMass,list,lower_scale,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,sq_sqrt (abs_nonneg _),mul_sum,mul_assoc]

theorem list_trace (b : ℝ) (K : I → ℝ) (G : I → X → ℂ) :
    trace (list b K G) = b^2 * ∑ i, |K i| * weight (G i) := by
  simp only [trace,list,weight_scale,mul_pow,sq_sqrt (abs_nonneg _),mul_sum,mul_assoc]

theorem penalty_le (ha : 0 < a) (hf : weight f ≤ a) (G : I → X → ℂ) :
    penalty f G a ≤ trace G := by
  exact sum_le_sum fun i _ => (div_le_iff₀ ha).mpr ((overlap_sq ..).trans
    (mul_le_mul_of_nonneg_left hf (weight_nonneg _)))

theorem penalty_none (h : ∀ i, overlap (G i) f = 0) (a : ℝ) : penalty f G a = 0 := by
  simp [penalty,h]

def signFactor (x : ℝ) : ℂ := if 0 ≤ x then 1 else -1

theorem sign_unit (x : ℝ) : ‖signFactor x‖ ≤ 1 := by
  unfold signFactor
  split <;> simp

theorem sign_scaled (b x : ℝ) :
    signFactor x * ((↑(b*√|x|):ℂ)*↑(b*√|x|)) = ↑(b^2*x) := by
  rw [←sq,←Complex.ofReal_pow,mul_pow,sq_sqrt (abs_nonneg _)]
  unfold signFactor
  split
  · rename_i h
    rw [abs_of_nonneg h,one_mul]
  rename_i h
  rw [abs_of_neg (lt_of_not_ge h)]
  push_cast
  ring

theorem pairing (b : ℝ) (K : I → ℝ) (G : I → X → ℂ) (φ ψ : Wave X) :
    (⟪pairs (list b K G) (fun i => signFactor (K i)) φ,ψ⟫_ℂ).re =
      b^2 * ∑ i, K i * (⟪φ,lower (G i) (lower (G i) ψ)⟫_ℂ).re := by
  rw [pairs,sum_inner,Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [list,raise_scale,raise_scale,map_smul,smul_smul,smul_smul,mul_assoc,sign_scaled,
    inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,raise_adj,raise_adj,mul_assoc]

variable {J : Type} [Fintype J] {B : J → X → ℂ} {K : J → ℝ}

theorem leakage (ha : 0 < a) (h : Included (list b K B) G)
    (ht : trace (list b K B) ≤ a) (f z : X → ℂ) (ψ : Wave X) :
    (b^2 * ∑ i, K i * (⟪raise z (core f G ha ψ),lower (B i) (lower (B i) ψ)⟫_ℂ).re)^2 ≤
      6*‖lower f ψ‖^2 * ‖lower z ψ‖^2 := by
  have he : ∀ i, (⟪raise z (core f G ha ψ),lower (B i) (lower (B i) ψ)⟫_ℂ).re =
      (⟪core f G ha ψ,lower (B i) (lower (B i) (lower z ψ))⟫_ℂ).re := by
    intro i
    rw [raise_adj,lower_comm z,lower_comm z]
  simp_rw [he]
  rw [←pairing,←sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _)
    ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm ..)) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (paired_bound h ht ha f (fun i => sign_unit (K i)) ψ) (sq_nonneg _)

theorem moves (ha : 0 < a) (hf : weight f ≤ a)
    (h : Included (fun i => scale b (B i)) G) (ψ : Wave X) :
    b^2 * ∑ i, ‖raise (B i) (core f G ha ψ)‖^2 ≤
      (1+b^2 * trace B / a)*‖ψ‖^2 := by
  have he := h.core_bound hf ha ψ
  have hz := mass_nonneg (fun i => scale b (B i)) (core f G ha ψ)
  have hy := he
  simp only [localMass,lower_scale,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,←mul_sum] at he
  simp only [raise_norm_sq,sum_add_distrib,←sum_mul,mul_add,add_mul,one_mul,trace]
  refine add_le_add ((le_add_of_nonneg_left (by positivity)).trans he) ?_
  rw [←mul_assoc,div_mul_eq_mul_div,le_div_iff₀ ha,mul_assoc, mul_assoc]
  have ho := (le_add_of_nonneg_right hz).trans hy
  have ht := mul_le_mul_of_nonneg_left ho (mul_nonneg (sq_nonneg b) (trace_nonneg B))
  unfold trace at ht
  linarith only [ht]

end Guard
end Moat
