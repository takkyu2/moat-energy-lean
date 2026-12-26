module

public import Moat.Shift
public import Moat.Fourier

/-! # Momentum projectors on fields of Fock vectors
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset
open scoped ComplexConjugate InnerProductSpace


variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def synth (v : Site L → E) (x : Site L) := ∑ k, plane k x • v k

theorem synth_parseval (v : Site L → E) : ∑ x, ‖synth v x‖ ^ 2 = ∑ k, ‖v k‖ ^ 2 := by
  have h (x : Site L) : synth v x = fourier v (-x) := by
    refine sum_congr rfl fun k _ => ?_
    rw [plane_comm k x, plane,plane,phase_comm (-x), phase_neg, phase_comm k,
      map_div₀, starRingEnd_self_apply,map_natCast]
  simp_rw [h]
  exact (Equiv.sum_comp (Equiv.neg _) (fun x => ‖fourier v x‖ ^ 2)).trans (parseval _)

theorem synth_finset (s : Finset (Site L)) (v : Site L → E) :
    ∑ x, ‖∑ k ∈ s, plane k x • v k‖ ^ 2 = ∑ k ∈ s, ‖v k‖ ^ 2 := by
  have h := synth_parseval (fun k => if k ∈ s then v k else 0)
  simpa only [synth, smul_ite, smul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter,
    apply_ite norm, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0)] using h

def kernel (s : Finset (Site L)) (x y : Site L) : ℂ :=
  ∑ k ∈ s, plane k x * conj (plane k y)

def band (s : Finset (Site L)) (x : Site L) : Module.End ℂ (Wave (Site L)) :=
  lower (kernel s x)

theorem kernel_weight (s : Finset (Site L)) (x : Site L) :
    weight (kernel s x) = s.card / volume L := by
  have h (y : Site L) :
      kernel s x y = conj (∑ k ∈ s, plane k y • conj (plane k x)) := by
    simp [kernel, map_sum, mul_comm]
  unfold weight
  simp_rw [h, RCLike.norm_conj]
  rw [synth_finset s (fun k => conj (plane k x))]
  simp [plane_norm, volume, div_eq_mul_inv]

theorem band_apply (s : Finset (Site L)) (x : Site L) (ψ : Wave (Site L)) :
    band s x ψ = ∑ k ∈ s, plane k x • mode k ψ := by
  simp only [band, lower_apply, kernel, sum_smul, mul_smul, mode_apply, fourier, smul_sum]
  rw [sum_comm]

theorem band_mass (s : Finset (Site L)) (ψ : Wave (Site L)) :
    ∑ x, ‖band s x ψ‖ ^ 2 = ∑ k ∈ s, ‖mode k ψ‖ ^ 2 := by
  simp_rw [band_apply]
  exact synth_finset s (fun k => mode k ψ)

theorem band_total (x : Site L) (ψ : Wave (Site L)) :
    band univ x ψ = ann x ψ := by
  simp_rw [band_apply,mode_apply]
  exact synthesis (fun i => ann i ψ) x

theorem band_comm (s t : Finset (Site L)) (x y : Site L) (ψ : Wave (Site L)) :
    band s x (band t y ψ) = band t y (band s x ψ) :=
  lower_comm _ _ _

theorem band_sub {s t : Finset (Site L)} (hst : s ⊆ t) (x : Site L)
    (ψ : Wave (Site L)) :
    band (t \ s) x ψ = band t x ψ - band s x ψ := by
  rw [band_apply,band_apply,band_apply,eq_sub_iff_add_eq]
  exact sum_sdiff hst

theorem band_mass_le {u : Repulsion} {N : ℕ} {ψ : Wave (Site L)} (h : State u N ψ)
    (s : Finset (Site L)) : ∑ x, ‖band s x ψ‖ ^ 2 ≤ (N : ℝ) := by
  rw [band_mass,← mode_mass h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

def shell (L : ℕ) [NeZero L] (s : ℝ) := univ.filter fun k : Site L => |g (momentum k)| ≤ s

@[simp] theorem mem_shell {s : ℝ} {k : Site L} : k ∈ shell L s ↔ |g (momentum k)| ≤ s := by
  simp [shell]

theorem shell_mono (L : ℕ) [NeZero L] {s t : ℝ} (h : s ≤ t) : shell L s ⊆ shell L t :=
  fun _ hk => mem_shell.mpr ((mem_shell.mp hk).trans h)

theorem shell_full (L : ℕ) [NeZero L] {s : ℝ} (h : 3 ≤ s) : shell L s = univ := by
  refine eq_univ_of_forall fun k => mem_shell.mpr (le_trans ?_ h)
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  norm_num
  exact g_sq_le_nine _

theorem shell_tail {s : ℝ} (hs : 0 < s) {t : Finset (Site L)}
    (ht : ∀ k ∈ t, k ∉ shell L s) (ψ : Wave (Site L)) :
    s^2 * ∑ x, ‖band t x ψ‖ ^ 2 ≤ kinetic ψ := by
  rw [band_mass,kinetic_eq,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := t) (subset_univ _)
    (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h := lt_of_not_ge (mt mem_shell.mpr (ht k hk))
  simpa only [sq_abs] using pow_le_pow_left₀ hs.le h.le 2

end Moat
