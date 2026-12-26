module

public import Moat.Clusters
public import Moat.Shift

/-! # Creation estimates for finite hard-core trials
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {X : Type} [Fintype X]

def size (v : X → ℂ) := ∑ i, ‖v i‖
def rms (v : X → ℂ) := √(weight v)

variable {v m : X → ℂ} {ψ : Wave X} {R a s : ℝ}

theorem size_nonneg (v : X → ℂ) : 0 ≤ size v := sum_nonneg fun _ _ => norm_nonneg _
theorem rms_nonneg (v : X → ℂ) : 0 ≤ rms v := sqrt_nonneg _
theorem rms_sq (v : X → ℂ) : rms v ^ 2 = weight v := sq_sqrt (weight_nonneg v)
theorem rms_conj (v : X → ℂ) : rms (conj v) = rms v := by simp [rms,weight]

theorem norm_linear_sum {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f : X → Y} (v : X → ℂ) (hf : ∀ i, ‖f i‖ ≤ R) :
    ‖∑ i, v i • f i‖ ≤ size v * R := by
  rw [size,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)

theorem put_op (v : X → ℂ) (ψ : Wave X) : ‖put v ψ‖ ≤ size v * ‖ψ‖ := by
  rw [put_apply]
  exact norm_linear_sum _ fun i => create_norm i ψ

theorem lower_op (h : Fits .hard ψ) (v : X → ℂ) : ‖lower v ψ‖ ≤ size v * ‖ψ‖ := by
  rw [lower_apply]
  exact norm_linear_sum _ (ann_norm h)

theorem lower_fits (h : Fits .hard ψ) (v : X → ℂ) : Fits .hard (lower v ψ) := by
  let P := Finsupp.supported ℂ ℂ {m : Occ X | Allowed .hard m}
  rw [lower_apply]
  exact P.sum_mem fun i _ => P.smul_mem (v i) (ann_fits h i)

theorem put_fits (h : Fits .hard ψ) (v : X → ℂ) : Fits .hard (put v ψ) :=
  (poly_put v).fits h

theorem project_raise (v : X → ℂ) (ψ : Wave X) :
    project X (raise (conj v) ψ) = put v (project X ψ) := by
  simp [raise_apply,put_apply,map_sum,project_cre]

theorem put_le (h : Fits .hard ψ) (v : X → ℂ) :
    ‖put v ψ‖ ≤ ‖lower (conj v) ψ‖ + rms v * ‖ψ‖ := by
  have he := project_raise v ψ
  rw [project_id h] at he
  rw [←he,←rms_conj v]
  exact (project_norm _).trans (raise_le _ _)

theorem centered_lower (v : X → ℂ) (h : ∑ i, conj (v i) * m i = 0)
    (hR : ∀ i, ‖ann i ψ - m i • ψ‖ ≤ R) :
    ‖lower (conj v) ψ‖ ≤ size v * R := by
  have he : lower (conj v) ψ = ∑ i, conj (v i) • (ann i ψ - m i • ψ) := by
    simp [lower_apply,smul_sub,smul_smul,sum_sub_distrib,←sum_smul,h]
  rw [he]
  have := norm_linear_sum (conj v) hR
  simpa [size] using this

theorem centered_put (h : Fits .hard ψ) (hu : ‖ψ‖ = 1)
    (h0 : ∑ i, conj (v i) * m i = 0) (hR : ∀ i, ‖ann i ψ - m i • ψ‖ ≤ R) :
    ‖put v ψ‖ ≤ size v * R + rms v := by
  have hp := put_le h v
  rw [hu,mul_one] at hp
  exact hp.trans (add_le_add (centered_lower v h0 hR) le_rfl)

/-- Two insertions of one mode, bounded before projection. -/
theorem put_twice_le (h : Fits .hard ψ) (hu : ‖ψ‖ = 1) (v : X → ℂ) :
    ‖put v (put v ψ)‖ ≤ ‖lower (conj v) (lower (conj v) ψ)‖ +
      2 * rms v * (‖lower (conj v) ψ‖ + rms v) := by
  let f := conj v
  have hf : rms f = rms v := rms_conj _
  have he := project_raise v (raise f ψ)
  rw [show f = conj v from rfl,project_raise v ψ,project_id h] at he
  rw [←he]
  have hb : ‖raise f ψ‖ ≤ ‖lower f ψ‖ + rms v := by
    have := raise_le f ψ
    rw [hu,mul_one] at this
    exact this.trans_eq (by rw [←hf]; rfl)
  have hl :
      ‖lower f (raise f ψ)‖ ≤ ‖lower f (lower f ψ)‖ + rms v * ‖lower f ψ‖ + rms v ^ 2 := by
    rw [lower_raise,overlap_self]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [←hf]; exact raise_le f (lower f ψ)
    · rw [norm_smul,hu,mul_one,Complex.norm_real,norm_of_nonneg (weight_nonneg _),
        ←hf,rms_sq]
  refine (project_norm _).trans ((raise_le f _).trans ?_)
  change _ + rms f * _ ≤ _
  rw [hf]
  refine (add_le_add hl (mul_le_mul_of_nonneg_left hb (rms_nonneg _))).trans_eq ?_
  dsimp only [f]
  ring

theorem put_twice_coarse (h : Fits .hard ψ) (hu : ‖ψ‖ = 1)
    (h0 : ∑ i, conj (v i) * m i = 0) (hR : ∀ i, ‖ann i ψ - m i • ψ‖ ≤ R) :
    ‖put v (put v ψ)‖ ≤ size v * (size v * R) +
      2 * rms v * (size v * R + rms v) := by
  have hc := centered_lower v h0 hR
  refine (put_twice_le h hu v).trans (add_le_add ?_
    (mul_le_mul_of_nonneg_left (add_le_add hc le_rfl)
      (mul_nonneg (by norm_num) (rms_nonneg _))))
  refine (lower_op (lower_fits h _) _).trans ?_
  rw [show size (conj v) = size v by simp [size]]
  exact mul_le_mul_of_nonneg_left hc (size_nonneg v)

end HC
end Moat
