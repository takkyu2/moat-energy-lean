module

public import Moat.Refill

/-! # Energy cost of compressing unrestricted bosonic states
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset
open scoped ComplexConjugate InnerProductSpace

section Stencil
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem fourier_inner (v w : Site L → E) :
    ∑ k, ⟪fourier v k, fourier w k⟫_ℂ = ∑ x, ⟪v x, w x⟫_ℂ := by
  calc
    _ = ∑ k, ∑ x, ⟪v x, plane k x • fourier w k⟫_ℂ := by
      apply sum_congr rfl
      intro k _
      conv => lhs; lhs; rw [fourier]
      simp only [sum_inner, inner_smul_left, starRingEnd_self_apply, inner_smul_right]
    _ = _ := by rw [sum_comm]; simp_rw [← inner_sum, synthesis]

theorem stencil_adj (v w : Site L → E) :
    ∑ x, ⟪v x, stencil w x⟫_ℂ = ∑ x, ⟪stencil v x, w x⟫_ℂ := by
  rw [←fourier_inner v,←fourier_inner (stencil v)]
  simp only [fourier_stencil,inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem stencil_l2 (v : Site L → E) :
    ∑ x, ‖stencil v x‖^2 ≤ 9 * ∑ x, ‖v x‖^2 := by
  rw [←parseval (stencil v),←parseval v,mul_sum]
  refine sum_le_sum fun k _ => ?_
  simp only [fourier_stencil,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_right (g_sq_le_nine _) (sq_nonneg _)

theorem cross_young (v w : E) {t : ℝ} (ht : 0 < t) :
    -(2 * (⟪v, w⟫_ℂ).re) ≤ ‖v‖^2 / t + t*‖w‖^2 := by
  have h := (neg_le_abs _).trans ((Complex.abs_re_le_norm ⟪v,w⟫_ℂ).trans (norm_inner_le_norm _ _))
  rw [← sub_le_iff_le_add, le_div_iff₀ ht]
  nlinarith only [sq_nonneg (‖v‖ - t*‖w‖),mul_le_mul_of_nonneg_right h ht.le]

end Stencil
namespace Crush
variable {X : Type}

def occupied (x : X) := HC.keep (fun m => m x ≠ 0)

theorem occupied_apply (x : X) (φ : Wave X) :
    occupied x φ = φ - HC.empty x φ := by
  ext m
  by_cases h : m x = 0 <;> simp [occupied,HC.keep_apply,HC.empty_apply,h]

theorem keep_sq (p : Occ X → Prop) (φ : Wave X) :
    ‖HC.keep p φ‖^2 = ∑ m ∈ φ.support, if p m then ‖φ m‖^2 else 0 := by
  rw [norm_ket_sq,←sum_filter]
  change ∑ m ∈ (φ.filter p).support, ‖(φ.filter p) m‖^2 = _
  rw [Finsupp.support_filter]
  refine sum_congr rfl fun m hm => ?_
  rw [Finsupp.filter_apply,ite_eq_left (mem_filter.mp hm).2]

theorem occupied_sq (x : X) (φ : Wave X) :
    ‖occupied x φ‖^2 ≤ ‖ann x φ‖^2 := by
  rw [ann_norm_sq,occupied,keep_sq]
  refine sum_le_sum fun m _ => ?_
  split
  · rename_i hb
    exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb)
  · positivity

theorem occupied_inner (x : X) (φ ψ : Wave X) :
    ⟪φ,occupied x ψ⟫_ℂ = ⟪occupied x φ,occupied x ψ⟫_ℂ := by
  change pairing φ (occupied x ψ) = pairing (occupied x φ) (occupied x ψ)
  refine sum_congr rfl fun m hm => ?_
  have hh := Finsupp.mem_support_iff.mp hm
  by_cases h : m x = 0
  · simp [occupied,HC.keep_apply,h] at hh
  · simp [occupied,HC.keep_apply,h]

variable {L : ℕ} [NeZero L]

/-- The removed annihilation field. -/
def bad (ψ : Wave (Site L)) (x : Site L) := occupied x (ann x ψ)

/-- h b, with h the dimensionless one-body kinetic matrix. -/
def hb (ψ : Wave (Site L)) := stencil (fun x => ga x ψ)

/-- Only the projection onto nonvacuum occupations of h b contributes. -/
def force (ψ : Wave (Site L)) := ∑ x, ‖occupied x (hb ψ x)‖^2

theorem force_le (ψ : Wave (Site L)) : force ψ ≤ 9 * kinetic ψ := by
  refine le_trans ?_ (stencil_l2 (fun x => ga x ψ))
  exact sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (HC.keep_norm _ _) _

theorem force_pair (ψ : Wave (Site L)) :
    force ψ ≤ ∑ x, ‖ann x (hb ψ x)‖^2 :=
  sum_le_sum fun _ _ => occupied_sq _ _

theorem bad_le (ψ : Wave (Site L)) : ∑ x, ‖bad ψ x‖^2 ≤ pairs ψ :=
  sum_le_sum fun _ _ => occupied_sq _ _

theorem clean_identity (ψ : Wave (Site L)) :
    clean ψ = kinetic ψ - 2 * (∑ x, ⟪occupied x (hb ψ x),bad ψ x⟫_ℂ).re +
        ∑ x, ‖stencil (bad ψ) x‖^2 := by
  have he : (fun i => HC.erase i ψ) = fun i => ann i ψ - bad ψ i := by
    ext1 i
    rw [bad,occupied_apply,sub_sub_cancel,HC.erase_apply]
  have hs : (∑ x, ⟪occupied x (hb ψ x),bad ψ x⟫_ℂ) =
      ∑ x, ⟪ga x ψ, stencil (bad ψ) x⟫_ℂ := by
    rw [stencil_adj]
    exact sum_congr rfl fun x _ => (occupied_inner x _ _).symm
  rw [hs,Complex.re_sum,clean,he,kinetic]
  simp only [ga_apply,HC.stencil_sub,norm_sub_sq (𝕜 := ℂ),sum_add_distrib,
    sum_sub_distrib,←mul_sum]
  rfl

theorem clean_le (ψ : Wave (Site L)) {t : ℝ} (ht : 0 < t) :
    clean ψ ≤ kinetic ψ + force ψ / t + (9+t)*pairs ψ := by
  have hc : -(2 * (∑ x, ⟪occupied x (hb ψ x),bad ψ x⟫_ℂ).re) ≤
      force ψ / t + t * ∑ x, ‖bad ψ x‖^2 := by
    rw [Complex.re_sum,force,mul_sum,←sum_neg_distrib,sum_div,mul_sum,←sum_add_distrib]
    exact sum_le_sum fun _ _ => cross_young _ _ ht
  rw [clean_identity]
  linarith only [hc,stencil_l2 (bad ψ),mul_le_mul_of_nonneg_left (bad_le ψ)
    (show 0 ≤ 9 + t by linarith)]

variable {u n : ℝ} {N : ℕ} {ψ : Wave (Site L)}

theorem with_force {v : Repulsion} (h : State v N ψ) (hn : 0 < n) (hn' : n < 1)
    (hle : n ≤ density L N) (hN : 2*N ≤ L^2) {t : ℝ} (ht : 0 < t) :
    volume L * reduced .hard n ≤ kinetic ψ + force ψ / t + (9+price L N+t)*pairs ψ + 100*N/L := by
  linarith only [compressed h hn hn' hle hN,clean_le ψ ht]

theorem compare_state {hu : 0 < u} (h : State (.finite u hu) N ψ)
    (hn : 0 < n) (hn' : n < 1) (hle : n ≤ density L N) (hN : 2*N ≤ L^2) :
    volume L * reduced .hard n ≤ (1+54/u) * form (.finite u hu) ψ + 100*N/L := by
  have hq := with_force h hn hn' hle hN (half_pos hu)
  have hp := mul_le_mul_of_nonneg_right (price_le hN) (pairs_nonneg ψ)
  have hf := div_le_div_of_nonneg_right (force_le ψ) (half_pos hu).le
  have hr : kinetic ψ + 9 * kinetic ψ / (u/2) + (27+u/2) * pairs ψ ≤
      (1+54/u) * form (.finite u hu) ψ := by
    simp only [form,Repulsion.strength]
    field_simp
    linarith only [kinetic_nonneg ψ]
  linarith only [hq,hp,hf,hr]

end Crush
end Moat
