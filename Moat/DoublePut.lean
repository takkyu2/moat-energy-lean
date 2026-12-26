module

public import Moat.ShapeNorm

/-! # Exact normal ordering of a pair of insertions
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {X : Type} [Fintype X]

abbrev Pair (X : Type) := X → X → ℂ

def upPair (V : Pair X) : Op X := ∑ i, cre i * raise (V i)
def downPair (V : Pair X) : Op X := ∑ i, lower (V i) * ann i

def mass₂ (V : Pair X) := ∑ i, size (V i)
def hsNorm (V : Pair X) := √(∑ i, weight (V i))

theorem upPair_apply (V : Pair X) (ψ : Wave X) :
    upPair V ψ = ∑ i, cre i (raise (V i) ψ) := by simp [upPair,LinearMap.sum_apply]

theorem downPair_apply (V : Pair X) (ψ : Wave X) :
    downPair V ψ = ∑ i, lower (V i) (ann i ψ) := by simp [downPair,LinearMap.sum_apply]

theorem project_upPair (V : Pair X) (ψ : Wave X) :
    project X (upPair (conj V) ψ) = put₂ V (project X ψ) := by
  simp only [upPair_apply,put₂_apply,map_sum,project_cre]
  exact sum_congr rfl fun i _ => congrArg (create i) (project_raise (V i) _)

theorem upPair_adj (V : Pair X) (ψ φ : Wave X) :
    ⟪upPair V ψ,φ⟫_ℂ = ⟪ψ,downPair V φ⟫_ℂ := by
  simp only [upPair_apply,downPair_apply,sum_inner,inner_sum,cre_adj,raise_adj]

theorem downPair_adj (V : Pair X) (ψ φ : Wave X) :
    ⟪downPair V ψ,φ⟫_ℂ = ⟪ψ,upPair V φ⟫_ℂ := by
  simp only [upPair_apply,downPair_apply,sum_inner,inner_sum,ann_adj,lower_adj]

variable {V : Pair X}

theorem ann_upPair (h : ∀ i j, V i j = V j i) (x : X) (ψ : Wave X) :
    ann x (upPair V ψ) = upPair V (ann x ψ) + (2 : ℂ) • raise (V x) ψ := by
  simp only [upPair_apply,map_sum,ann_cre,ann_raise,map_add,map_smul,sum_add_distrib,
    sum_ite_eq,mem_univ,ite_true]
  have he : ∑ i, conj (V i x) • cre i ψ = raise (V x) ψ := by
    rw [raise_apply]
    exact sum_congr rfl fun i _ => by rw [h]
  rw [he,two_smul,add_assoc]

theorem lower_upPair (h : ∀ i j, V i j = V j i) (f : X → ℂ) (ψ : Wave X) :
    lower f (upPair V ψ) = upPair V (lower f ψ) +
      (2 : ℂ) • ∑ i, f i • raise (V i) ψ := by
  simp only [lower_apply,ann_upPair h,map_sum,map_smul,smul_add,sum_add_distrib,
    smul_sum,smul_comm (2 : ℂ)]

theorem pair_order (h : ∀ i j, V i j = V j i) (ψ : Wave X) :
    downPair V (upPair V ψ) = upPair V (downPair V ψ) +
      (4 : ℂ) • (∑ i, raise (V i) (lower (V i) ψ)) +
      (2 : ℂ) • (∑ i, (weight (V i) : ℂ) • ψ) := by
  have he : ∑ i, ∑ j, V i j • raise (V j) (ann i ψ) =
      ∑ j, raise (V j) (lower (V j) ψ) := by
    rw [sum_comm]
    simp only [lower_apply,map_sum,map_smul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h]
  simp only [downPair_apply,ann_upPair h,map_add,map_smul,lower_upPair h,lower_raise,
    overlap_self,smul_add,sum_add_distrib,←smul_sum,←map_sum]
  rw [he]
  module

theorem hs_sq (V : Pair X) : hsNorm V ^ 2 = ∑ i, weight (V i) :=
  sq_sqrt (sum_nonneg (fun _ _ => weight_nonneg _))

theorem upPair_norm_sq (h : ∀ i j, V i j = V j i) (ψ : Wave X) :
    ‖upPair V ψ‖ ^ 2 = ‖downPair V ψ‖ ^ 2 +
      4 * ∑ i, ‖lower (V i) ψ‖ ^ 2 + 2 * hsNorm V ^ 2 * ‖ψ‖ ^ 2 := by
  rw [←inner_norm_sq,←downPair_adj,pair_order h,hs_sq]
  simp only [inner_add_left,upPair_adj,inner_smul_left,map_ofNat,sum_inner,raise_adj,
    Complex.conj_ofReal]
  simp only [Complex.add_re,Complex.mul_re,Complex.re_sum,inner_norm_sq,Complex.ofReal_re,
    ←sum_mul]
  norm_num
  ring

theorem upPair_le (h : ∀ i j, V i j = V j i) (ψ : Wave X) :
    ‖upPair V ψ‖ ≤ ‖downPair V ψ‖ +
      2 * √(∑ i, ‖lower (V i) ψ‖ ^ 2) + 2 * hsNorm V * ‖ψ‖ := by
  have hp : 0 ≤ hsNorm V := sqrt_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [upPair_norm_sq h]
  refine le_trans (b := (‖downPair V ψ‖ ^ 2 +
    (2 * √(∑ i, ‖lower (V i) ψ‖ ^ 2)) ^ 2) + (2 * hsNorm V * ‖ψ‖)^2) ?_ ?_
  · rw [mul_pow 2,sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (hsNorm V)) (sq_nonneg ‖ψ‖)]
  · have aux (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : x^2+y^2 ≤ (x+y)^2 := by nlinarith
    exact (add_le_add (aux _ _ (by positivity) (by positivity)) le_rfl).trans
      (aux _ _ (by positivity) (by positivity))

theorem mass₂_nonneg (V : Pair X) : 0 ≤ mass₂ V := sum_nonneg fun _ _ => size_nonneg _

theorem hs_nonneg (V : Pair X) : 0 ≤ hsNorm V := sqrt_nonneg _

theorem hs_conj (V : Pair X) : hsNorm (conj V) = hsNorm V := by simp [hsNorm,weight]

theorem mass₂_conj (V : Pair X) : mass₂ (conj V) = mass₂ V := by simp [mass₂,size]

theorem downPair_le {ψ : Wave X} {p : ℝ} (h : ∀ i j, ‖ann i (ann j ψ)‖ ≤ p)
    (V : Pair X) : ‖downPair V ψ‖ ≤ mass₂ V * p := by
  rw [downPair_apply,mass₂,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [lower_apply]
  exact norm_linear_sum _ fun j => h j i

def contract (V : Pair X) (m : X → ℂ) (i : X) := ∑ j, conj (V i j) * m j

theorem lower_displaced {m : X → ℂ} {R : ℝ} {ψ : Wave X}
    (hu : ‖ψ‖ = 1) (h : ∀ i, ‖ann i ψ - m i • ψ‖ ≤ R) (V : Pair X) (i : X) :
    ‖lower ((conj V) i) ψ‖ ≤ ‖contract V m i‖ + size (V i)*R := by
  have he : lower ((conj V) i) ψ =
      contract V m i • ψ + ∑ j, conj (V i j) • (ann j ψ - m j • ψ) := by
    simp [lower_apply,contract,smul_sub,smul_smul,sum_sub_distrib,sum_smul]
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (by rw [norm_smul,hu,mul_one]) ?_)
  simpa [size] using norm_linear_sum (conj (V i)) h

theorem displaced_rms {m : X → ℂ} {R : ℝ} {ψ : Wave X}
    (hu : ‖ψ‖ = 1) (hR : 0 ≤ R) (h : ∀ i, ‖ann i ψ - m i • ψ‖ ≤ R) (V : Pair X) :
    √(∑ i, ‖lower ((conj V) i) ψ‖ ^ 2) ≤ rms (contract V m) + mass₂ V * R := by
  let a (i : X) := ‖contract V m i‖
  let b (i : X) := size (V i)*R
  have ha : ∀ i, 0 ≤ a i := fun _ => norm_nonneg _
  have hb : ∀ i, 0 ≤ b i := fun _ => mul_nonneg (size_nonneg _) hR
  have hs : √(∑ i, (a i + b i) ^ 2) ≤ √(∑ i, a i ^ 2) + √(∑ i, b i ^ 2) := by
    have he := norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)
    simpa only [←WithLp.toLp_add,PiLp.norm_eq_of_L2,WithLp.ofLp_toLp,Pi.add_apply,
      Real.norm_eq_abs,sq_abs] using he
  have hl : √(∑ i, b i ^ 2) ≤ ∑ i, b i := by
    exact sqrt_le_iff.mpr ⟨sum_nonneg fun _ _ => hb _,
      sum_sq_le_sq_sum_of_nonneg (fun i _ => hb i)⟩
  have hh : ∑ i, b i = mass₂ V * R := (sum_mul _ _ _).symm
  refine (sqrt_le_sqrt (sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (lower_displaced hu h V i) 2))).trans ?_
  exact hs.trans (add_le_add le_rfl (hl.trans_eq hh))

theorem put₂_op (V : Pair X) (ψ : Wave X) : ‖put₂ V ψ‖ ≤ mass₂ V * ‖ψ‖ := by
  rw [put₂_apply,mass₂,sum_mul]
  exact (norm_sum_le _ _).trans
    (sum_le_sum fun i _ => (create_norm i _).trans (put_op (V i) ψ))

/-- The expensive row contraction is centered at m before summing. -/
theorem put₂_le {m : X → ℂ} {R p : ℝ} {ψ : Wave X}
    (hf : Fits .hard ψ) (hu : ‖ψ‖ = 1)
    (hR : 0 ≤ R) (h : ∀ i, ‖ann i ψ - m i • ψ‖ ≤ R)
    (hp : ∀ i j, ‖ann i (ann j ψ)‖ ≤ p)
    (hs : ∀ i j, V i j = V j i) :
    ‖put₂ V ψ‖ ≤ 2 * hsNorm V + 2 * rms (contract V m) + mass₂ V * (2*R + p) := by
  have he := project_upPair V ψ
  rw [project_id hf] at he
  rw [←he]
  refine (project_norm _).trans ((upPair_le (V := conj V)
    (fun i j => congrArg (conj : ℂ → ℂ) (hs i j)) ψ).trans ?_)
  rw [hu,hs_conj]
  have hd := downPair_le hp (conj V)
  rw [mass₂_conj] at hd
  linarith [displaced_rms hu hR h V]

end HC
end Moat
