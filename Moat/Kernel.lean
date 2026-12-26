module

public import Moat.Envelope
public import Moat.Carriers

/-! # Existence of a dimer kernel with all normalization and cancellation properties
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {L M K : ℕ} [NeZero L]

def amplitude (t : ℝ) (M : ℕ) := 128 * t^2 * √M

theorem kernel_exists (h : L = 64 * M * K) (hM : 0 < M) (hK : 0 < K)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ (m : Site L → ℂ) (V : Site L → Site L → ℂ),
      (∀ i, ‖m i‖ = t) ∧ (∀ i, stencil m i = 0) ∧
      (∀ i j, V i j = V j i) ∧ (∀ i, V i i = -(m i)^2) ∧
      (∀ i, ∑ j, conj (V i j) * m j = 0) ∧
      (∀ i j, ‖V i j‖ ≤ 2*t^2) ∧
      (∀ i, rms (V i) ≤ amplitude t M) ∧
      (∀ i, size (V i) ≤ 64 * M * amplitude t M) ∧
      (∀ i, rms (stencil V i) ≤ 3 * amplitude t M / M) ∧
      (∀ i, size (stencil V i) ≤ 192 * amplitude t M) := by
  have h4 : 4 ∣ L := h.symm ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  obtain ⟨m,hm,hm₂,hf,hg⟩ := carrier h4 ht
  obtain ⟨u,⟨r,hr,hr'⟩,he,hu,ha,hs,hb,hd⟩ := envelope_exists h hM hK
  let z := -(t : ℂ)^2 / (2 * r)
  have hp : 1 ≤ 2*r := by linarith
  have hz : ‖z‖ ≤ t^2 := by
    simp only [z,norm_div,norm_neg,norm_pow,norm_mul,Complex.norm_ofNat,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
      abs_of_nonneg (show 0 ≤ r by linarith)]
    exact div_le_self (sq_nonneg _) hp
  refine ⟨m,corr z u,hm,hg,corr_symm _ he,?_,corr_orth z u hf,?_,?_,?_,?_,?_⟩
  · intro i
    have hr₀ : (r : ℂ) ≠ 0 := by exact_mod_cast (show 0 < r by linarith).ne'
    rw [corr,sub_self,axial_zero he,hr',hm₂]
    exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hr₀)
  · intro i j
    rw [corr,norm_mul,axial]
    have hx := (norm_add_le _ _).trans (add_le_add (hu (i-j+ex L)) (hu (i-j-ex L)))
    exact (mul_le_mul hz hx (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  · intro i
    refine (corr_rms _ _ i).trans ((mul_le_mul hz (mul_le_mul_of_nonneg_left ha
      (by norm_num : (0:ℝ) ≤ 2)) (mul_nonneg (by norm_num) (rms_nonneg _)) (sq_nonneg _)).trans_eq ?_)
    unfold amplitude; ring
  · intro i
    refine (corr_size _ _ i).trans ((mul_le_mul hz (mul_le_mul_of_nonneg_left hs
      (by norm_num : (0:ℝ) ≤ 2)) (mul_nonneg (by norm_num) (size_nonneg _)) (sq_nonneg _)).trans_eq ?_)
    unfold amplitude; ring
  · intro i
    rw [stencil_corr]
    refine (corr_rms _ _ i).trans ((mul_le_mul hz (mul_le_mul_of_nonneg_left hb
      (by norm_num : (0:ℝ) ≤ 2)) (mul_nonneg (by norm_num) (rms_nonneg _)) (sq_nonneg _)).trans_eq ?_)
    unfold amplitude; ring
  · intro i
    rw [stencil_corr]
    refine (corr_size _ _ i).trans ((mul_le_mul hz (mul_le_mul_of_nonneg_left hd
      (by norm_num : (0:ℝ) ≤ 2)) (mul_nonneg (by norm_num) (size_nonneg _)) (sq_nonneg _)).trans_eq ?_)
    unfold amplitude; ring

open Filter Topology

/-- Fix the momentum width first and then let the side tend to infinity. -/
theorem over_large_boxes {a b : ℝ} (hM : 0 < M)
    (h : ∀ K, 0 < K → a ≤ b + 100 / (↑(64 * M * K : ℕ) : ℝ)) : a ≤ b := by
  have hh : Tendsto (fun k : ℕ => (↑(64*M*k : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp (f := fun k : ℕ => 64*M*k)
    exact tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left _ (by positivity)) tendsto_id
  have ht := (tendsto_const_nhds (x := b)).add
    ((tendsto_const_nhds (x := (100:ℝ))).div_atTop hh)
  rw [add_zero] at ht
  exact ge_of_tendsto ht ((eventually_gt_atTop (0:ℕ)).mono h)

theorem dimer_bulk (u : Repulsion) {n t : ℝ} (hn : 0 < n) (hn' : n < 1)
    (ht₀ : 0 ≤ t) (ht : t ≤ 1/4) (hM : 0 < M) (hs : 64*M*amplitude t M ≤ 1/4)
    (ha : 8 * amplitude t M ≤ t) (hnt : n ≤ (t/2)^2) :
    reduced u n ≤ (192 * amplitude t M * (4 * amplitude t M) + 3 * amplitude t M / M +
      3 * (4 * (t + (64*M*amplitude t M)^2 + amplitude t M) * amplitude t M))^2 := by
  refine over_large_boxes hM fun K hK => ?_
  have : NeZero (64*M*K) := ⟨by positivity⟩
  obtain ⟨m,V,hm,hg,hv,hdiag,h0,_,hav,hsv,hb,hd⟩ :=
    kernel_exists (L := 64*M*K) rfl hM hK ht₀
  exact dimer_upper u hn hn' hv hdiag hg h0 ht hs hm ha hnt hsv hav hd hb

end HC
end Moat
