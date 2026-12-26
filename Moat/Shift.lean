module

public import Moat.Model

/-! # A sector-independent test of a pair of annihilations
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset
open scoped ComplexConjugate InnerProductSpace


variable {X : Type} [Fintype X]

def lower (f : X → ℂ) : Module.End ℂ (Wave X) := ∑ x, f x • ann x
def raise (f : X → ℂ) : Module.End ℂ (Wave X) := ∑ x, conj (f x) • cre x

def overlap (f g : X → ℂ) : ℂ := ∑ x, f x * conj (g x)
def weight (f : X → ℂ) : ℝ := ∑ x, ‖f x‖ ^ 2

theorem weight_nonneg (f : X → ℂ) : 0 ≤ weight f := sum_nonneg fun _ _ => sq_nonneg _

theorem overlap_self (f : X → ℂ) : overlap f f = (weight f : ℂ) := by
  simp only [overlap, weight, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_sum]

theorem lower_apply (f : X → ℂ) (ψ : Wave X) : lower f ψ = ∑ x, f x • ann x ψ := by
  simp [lower, LinearMap.sum_apply]

theorem raise_apply (f : X → ℂ) (ψ : Wave X) : raise f ψ = ∑ x, conj (f x) • cre x ψ := by
  simp [raise, LinearMap.sum_apply]

theorem lower_adj (f : X → ℂ) (ψ φ : Wave X) :
    ⟪lower f ψ,φ⟫_ℂ = ⟪ψ,raise f φ⟫_ℂ := by
  simp only [lower_apply,raise_apply, sum_inner, inner_smul_left, inner_sum,
    inner_smul_right, ann_adj]

theorem raise_adj (f : X → ℂ) (ψ φ : Wave X) :
    ⟪raise f ψ,φ⟫_ℂ = ⟪ψ,lower f φ⟫_ℂ := by
  rw [← inner_conj_symm, ← lower_adj, inner_conj_symm]

theorem lower_add (f g : X → ℂ) : lower (f+g) = lower f + lower g := by
  simp [lower, add_smul, sum_add_distrib]

theorem lower_comm (f g : X → ℂ) (ψ : Wave X) :
    lower f (lower g ψ) = lower g (lower f ψ) := by
  simp only [lower_apply, map_sum, map_smul, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [ann_comm, smul_comm]

theorem ann_raise (x : X) (f : X → ℂ) (ψ : Wave X) :
    ann x (raise f ψ) = raise f (ann x ψ) + conj (f x) • ψ := by
  simp [raise_apply, map_sum, map_smul, ann_cre, smul_add, smul_ite, sum_add_distrib]

theorem lower_raise (f g : X → ℂ) (ψ : Wave X) :
    lower f (raise g ψ) = raise g (lower f ψ) + overlap f g • ψ := by
  simp only [lower_apply, ann_raise, overlap, map_sum, map_smul, smul_add,
    sum_add_distrib, sum_smul, smul_smul]

theorem inner_norm_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : E) :
    (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v

theorem raise_norm_sq (f : X → ℂ) (ψ : Wave X) :
    ‖raise f ψ‖ ^ 2 = ‖lower f ψ‖ ^ 2 + weight f * ‖ψ‖ ^ 2 := by
  rw [← inner_norm_sq, ← lower_adj, lower_raise, overlap_self, inner_add_left,
      raise_adj, inner_smul_left, Complex.conj_ofReal, Complex.add_re, inner_norm_sq]
  rw [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,inner_norm_sq]

theorem lower_le_raise (f : X → ℂ) (ψ : Wave X) :
    ‖lower f ψ‖ ≤ ‖raise f ψ‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [raise_norm_sq]
  exact le_add_of_nonneg_right (mul_nonneg (weight_nonneg f) (sq_nonneg _))

theorem Fixed.lower {ψ : Wave X} {N : ℕ} (h : Fixed N ψ) (f : X → ℂ) :
    Fixed (N - 1) (Moat.lower f ψ) := by
  rw [lower_apply]
  let S := Finsupp.supported ℂ ℂ {m : Occ X | number m = N-1}
  exact S.sum_mem (fun x _ => S.smul_mem (f x) (h.ann x))

theorem Fixed.raise {ψ : Wave X} {N : ℕ} (h : Fixed N ψ) (f : X → ℂ) :
    Fixed (N + 1) (Moat.raise f ψ) := by
  rw [raise_apply]
  let S := Finsupp.supported ℂ ℂ {m : Occ X | number m = N+1}
  exact S.sum_mem (fun x _ => S.smul_mem (conj (f x)) (h.cre x))

/-- AA† is bounded below by the positive commutator on every particle sector. -/
theorem solve_pair {N : ℕ} {ψ : Wave X} (h : Fixed N ψ) (f : X → ℂ) (hf : 0 < weight f) :
    ∃ w : Wave X, lower f (raise f w) = lower f ψ := by
  let S := sector X (.finite 1 one_pos) (N-1)
  let D := (lower f).comp (raise f)
  have hs (v : Wave X) (hv : v ∈ S) : D v ∈ S := by
    obtain ⟨h₁,_⟩ := (mem_sector ..).mp hv
    refine (mem_sector ..).mpr ⟨?_, fits_finite _ _ _⟩
    simpa [D] using ((h₁.raise f).lower f)
  have hinj : Function.Injective (D.restrict hs) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hz : lower f (raise f v.val) = 0 := congrArg Subtype.val hv
    have h0 : ‖raise f v.val‖ ^ 2 = 0 := by
      rw [← inner_norm_sq, ← lower_adj, hz, inner_zero_left, Complex.zero_re]
    rw [raise_norm_sq] at h0
    have hs' : ‖v.val‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith [sq_nonneg ‖lower f v.val‖]) hf)
        (sq_nonneg _)
    exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hs'))
  have hm : lower f ψ ∈ S := (mem_sector ..).mpr ⟨h.lower _, fits_finite _ _ _⟩
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hinj ⟨_,hm⟩
  exact ⟨v.val, congrArg Subtype.val hv⟩

theorem solve_bound {ψ w : Wave X} {f : X → ℂ}
    (hw : lower f (raise f w) = lower f ψ) :
    ‖raise f w‖ ≤ ‖ψ‖ := by
  have he : ‖raise f w‖ ^ 2 = (⟪ψ,raise f w⟫_ℂ).re := by
    rw [← inner_norm_sq, ← lower_adj, hw, lower_adj]
  have h := (Complex.re_le_norm _).trans (norm_inner_le_norm ψ (raise f w))
  rw [← he] at h
  nlinarith [norm_nonneg ψ]

theorem solve_signal {ψ w : Wave X} {f : X → ℂ}
    (hw : lower f (raise f w) = lower f ψ) :
    ‖lower f ψ‖ ^ 2 - weight f * ‖ψ‖ ^ 2 ≤ (⟪lower f w, lower f (lower f ψ)⟫_ℂ).re := by
  have he : raise f (lower f w) = lower f ψ - (weight f : ℂ) • w := by
    rw [← hw, lower_raise,overlap_self,add_sub_cancel_right]
  have hh : (⟪w,lower f ψ⟫_ℂ).re = ‖raise f w‖ ^ 2 := by
    rw [← hw, ← raise_adj,inner_norm_sq]
  rw [← raise_adj, he,inner_sub_left, Complex.sub_re,inner_norm_sq,inner_smul_left,
    Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,hh]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (solve_bound hw) _) (weight_nonneg _)) _

theorem solve_commute {ψ w : Wave X} {f : X → ℂ}
    (hw : lower f (raise f w) = lower f ψ) (g : X → ℂ) :
    ‖lower g (lower f w)‖ ≤ ‖lower g ψ - overlap g f • w‖ := by
  rw [lower_comm]
  refine (lower_le_raise _ _).trans (solve_bound ?_)
  have he := congrArg (lower g) hw
  rw [lower_comm g, lower_raise g, map_add, lower_comm g] at he
  rw [map_sub]
  exact eq_sub_of_add_eq he

theorem overlap_le (g f : X → ℂ) :
    ‖overlap g f‖ ≤ Real.sqrt (weight g) * Real.sqrt (weight f) := by
  unfold overlap
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, RCLike.norm_conj]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ (fun i => ‖g i‖) (fun i => ‖f i‖)

theorem raise_le (f : X → ℂ) (ψ : Wave X) :
    ‖raise f ψ‖ ≤ ‖lower f ψ‖ + Real.sqrt (weight f) * ‖ψ‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [raise_norm_sq,add_sq, mul_pow, Real.sq_sqrt (weight_nonneg _)]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

theorem solve_cross {ψ w : Wave X} {f : X → ℂ}
    (hw : lower f (raise f w) = lower f ψ) (g : X → ℂ) :
    ‖raise g (lower f w)‖ ≤ ‖lower g ψ‖ + 2 * Real.sqrt (weight g) * ‖ψ‖ := by
  have h₁ : Real.sqrt (weight f) * ‖w‖ ≤ ‖ψ‖ := by
    apply le_trans _ (solve_bound hw)
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [raise_norm_sq,mul_pow,Real.sq_sqrt (weight_nonneg _)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h₂ := (lower_le_raise f w).trans (solve_bound hw)
  have h₃ : ‖overlap g f • w‖ ≤ Real.sqrt (weight g) * ‖ψ‖ := by
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_right (overlap_le g f) (norm_nonneg w)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _)
  refine (raise_le ..).trans ?_
  have hc := (solve_commute hw g).trans (norm_sub_le _ _)
  linarith only [hc,h₃,mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg (weight g))]

/-- Bounded test vector for the two-particle signal. It controls the cost of
transferring *any* other annihilation to the testing side, including overlap. -/
theorem pair_test {N : ℕ} {ψ : Wave X} (h : Fixed N ψ) (f : X → ℂ) :
    ∃ χ : Wave X, ‖χ‖ ≤ ‖ψ‖ ∧
      ‖lower f ψ‖ ^ 2 - weight f * ‖ψ‖ ^ 2 ≤ (⟪χ, lower f (lower f ψ)⟫_ℂ).re ∧
      ∀ g : X → ℂ, ‖raise g χ‖ ≤ ‖lower g ψ‖ + 2 * Real.sqrt (weight g) * ‖ψ‖ := by
  rcases (weight_nonneg f).eq_or_lt with hf | hf
  · have hzero : ∀ x, f x = 0 := by
      intro x
      have hx := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖f i‖).mp hf.symm x (mem_univ _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    refine ⟨0, by simp, ?_, fun g => ?_⟩
    · simp [← hf, lower_apply, hzero]
    · rw [map_zero,norm_zero]; positivity
  · obtain ⟨w,hw⟩ := solve_pair h f hf
    exact ⟨lower f w, (lower_le_raise _ _).trans (solve_bound hw), solve_signal hw, solve_cross hw⟩

end Moat
