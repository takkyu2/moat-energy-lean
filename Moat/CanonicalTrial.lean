module

public import Moat.Mixed

/-! # A canonical variational principle for trial states with fluctuating charge
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Filter Topology
open scoped ComplexConjugate InnerProductSpace

section Split
variable {X : Type} [Fintype X]

def slice (r : ℕ) (ψ : Wave X) : Wave X := ψ.filter (fun m => number m = r)

def spectrum (ψ : Wave X) : Finset ℕ := ψ.support.image number

def mass (ψ : Wave X) := ∑ x, ‖ann x ψ‖ ^ 2

theorem slice_fixed (r : ℕ) (ψ : Wave X) : Fixed r (slice r ψ) := by
  intro m hm
  simp only [slice,Finsupp.support_filter,mem_filter] at hm
  exact hm.2

theorem slice_fits {u : Repulsion} {ψ : Wave X} (h : Fits u ψ) (r : ℕ) :
    Fits u (slice r ψ) := by
  intro m hm
  simp only [slice,Finsupp.support_filter,mem_filter] at hm
  exact h _ hm.1

theorem slice_pos {ψ : Wave X} {r : ℕ} (hr : r ∈ spectrum ψ) :
    0 < ‖slice r ψ‖ := by
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hr
  apply norm_pos_iff.mpr
  intro he
  have hc : m ∈ (slice (number m) ψ).support := by simp [slice,hm]
  simp [he] at hc

theorem sum_slice_sq (ψ : Wave X) (f : Occ X → ℝ) :
    ∑ r ∈ spectrum ψ, ∑ m ∈ (slice r ψ).support, f m * ‖slice r ψ m‖ ^ 2 =
      ∑ m ∈ ψ.support, f m * ‖ψ m‖ ^ 2 := by
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem number hi)]
  simp only [spectrum,slice,Finsupp.support_filter]
  refine sum_congr rfl fun r _ => sum_congr rfl fun m hm => ?_
  rw [Finsupp.filter_apply, ite_eq_left (mem_filter.mp hm).2]

theorem slices_unit (ψ : Wave X) :
    ∑ r ∈ spectrum ψ, ‖slice r ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simpa only [norm_ket_sq,one_mul] using sum_slice_sq ψ (fun _ => 1)

theorem slices_mass (ψ : Wave X) :
    ∑ r ∈ spectrum ψ, ‖slice r ψ‖ ^ 2 * r = mass ψ := by
  rw [mass,total_number,←sum_slice_sq ψ]
  refine sum_congr rfl fun r _ => ?_
  rw [← total_number,(slice_fixed r ψ).mass,mul_comm]

theorem mass_le {ψ : Wave X} (h : Fits .hard ψ) (hu : ‖ψ‖ = 1) :
    mass ψ ≤ Fintype.card X := by
  rw [mass,total_number]
  calc
    _ ≤ ∑ m ∈ ψ.support, (Fintype.card X : ℝ) * ‖ψ m‖ ^ 2 := by
      refine sum_le_sum fun m hm => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact_mod_cast (show number m ≤ Fintype.card X from by
        simpa [number] using sum_le_sum (s := univ) (fun x _ => h m hm rfl x))
    _ = _ := by rw [← mul_sum,←norm_ket_sq,hu,one_pow,mul_one]

/-- The total squared norm splits whenever a linear map removes a fixed number. -/
theorem slices_op (ψ : Wave X) (A : Module.End ℂ (Wave X)) (d : ℕ)
    (h : ∀ r m, A (slice r ψ) m = if number m + d = r then A ψ m else 0) :
    ∑ r ∈ spectrum ψ, ‖A (slice r ψ)‖ ^ 2 = ‖A ψ‖ ^ 2 := by
  have he (r : ℕ) : A (slice r ψ) = (A ψ).filter (fun m => number m + d = r) := by
    ext m
    rw [Finsupp.filter_apply,h]
  have hmem (m : Occ X) (hm : m ∈ (A ψ).support) : number m + d ∈ spectrum ψ := by
    by_contra hc
    have hz : slice (number m + d) ψ = 0 := by
      ext k
      by_cases hnk : number k = number m + d
      · have : ψ k = 0 := by
          by_contra hn
          exact hc (mem_image.mpr ⟨k,Finsupp.mem_support_iff.mpr hn,hnk⟩)
        simp [slice,hnk,this]
      · simp [slice,hnk]
    have ha := h (number m + d) m
    rw [hz,map_zero,Finsupp.zero_apply,ite_eq_left rfl] at ha
    exact Finsupp.mem_support_iff.mp hm ha.symm
  rw [norm_ket_sq,←sum_fiberwise_of_maps_to (g := fun m => number m + d) hmem]
  refine sum_congr rfl fun r _ => ?_
  rw [he,norm_ket_sq,Finsupp.support_filter]
  refine sum_congr rfl fun m hm => ?_
  rw [Finsupp.filter_apply,ite_eq_left (mem_filter.mp hm).2]

end Split

variable {L : ℕ} [NeZero L]

theorem slices_kinetic (ψ : Wave (Site L)) :
    ∑ r ∈ spectrum ψ, kinetic (slice r ψ) = kinetic ψ := by
  unfold kinetic
  rw [sum_comm]
  refine sum_congr rfl fun x _ => slices_op ψ (ga x) 1 fun r m => ?_
  by_cases h : number m + 1 = r <;>
    simp [ga_apply,stencil,ann_apply,slice,h]

theorem slices_form (u : Repulsion) (ψ : Wave (Site L)) :
    ∑ r ∈ spectrum ψ, form u (slice r ψ) = form u ψ := by
  unfold form pairs
  rw [sum_add_distrib,slices_kinetic,← mul_sum,sum_comm]
  congr 2
  refine sum_congr rfl fun x _ => slices_op ψ ((ann x) ∘ₗ (ann x)) 2 fun r m => ?_
  by_cases h : number m + 2 = r <;>
    simp [ann_apply,slice,h]

def unitVec {X : Type} (ψ : Wave X) := (‖ψ‖ : ℂ)⁻¹ • ψ

theorem unitVec_norm {X : Type} {ψ : Wave X} (hp : 0 < ‖ψ‖) : ‖unitVec ψ‖ = 1 := by
  rw [unitVec,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    inv_mul_cancel₀ hp.ne']

theorem Fits.smul {X : Type} {ψ : Wave X} {u : Repulsion} (h : Fits u ψ) (c : ℂ) :
    Fits u (c • ψ) :=
  fun m hm => h m (Finsupp.support_smul hm)

theorem state_slice {u : Repulsion} {ψ : Wave (Site L)} (h : Fits u ψ)
    (r : ↥(spectrum ψ)) : State u r.val (unitVec (slice r.val ψ)) := by
  refine ⟨fun m hm => slice_fixed _ _ _ (Finsupp.support_smul hm),
    (slice_fits h _).smul _,unitVec_norm (slice_pos r.property)⟩

theorem form_scaled (u : Repulsion) (ψ : Wave (Site L)) (c : ℂ) :
    form u (c • ψ) = ‖c‖ ^ 2 * form u ψ := by
  simp only [form,kinetic,pairs,map_smul,norm_smul,mul_pow,←mul_sum]
  ring

theorem unitVec_form {ψ : Wave (Site L)} (hp : 0 < ‖ψ‖) (u : Repulsion) :
    ‖ψ‖ ^ 2 * form u (unitVec ψ) = form u ψ := by
  rw [unitVec,form_scaled,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    ←mul_assoc,←mul_pow,mul_inv_cancel₀ hp.ne',one_pow,one_mul]

theorem canonical_trial {ψ : Wave (Site L)} {u : Repulsion} (h : Fits u ψ) (hu : ‖ψ‖ = 1)
    {n : ℝ} (hn : 0 < n) (hn' : n < 1) (hρ : n ≤ mass ψ / volume L) :
    reduced u n ≤ form u ψ / volume L + 100 * (mass ψ / volume L) / L := by
  let q (r : ↥(spectrum ψ)) := ‖slice r.val ψ‖ ^ 2
  have hq : ∀ i, 0 < q i := fun i => pow_pos (slice_pos i.property) _
  have hs : ∑ i, q i = 1 := by
    rw [←attach_eq_univ]
    exact (sum_attach (spectrum ψ) (fun i => ‖slice i ψ‖^2)).trans
      ((slices_unit ψ).trans (by rw [hu,one_pow]))
  have hnq : ∑ i : ↥(spectrum ψ), q i * (i.val : ℝ) = mass ψ := by
    rw [←attach_eq_univ]
    exact (sum_attach (spectrum ψ) (fun i => ‖slice i ψ‖^2 * i)).trans (slices_mass ψ)
  have he : ∑ i : ↥(spectrum ψ), q i * form u (unitVec (slice i.val ψ)) = form u ψ := by
    refine Eq.trans (sum_congr rfl fun i _ => unitVec_form (slice_pos i.property) u) ?_
    rw [←attach_eq_univ]
    exact (sum_attach (spectrum ψ) (fun i => form u (slice i ψ))).trans (slices_form u ψ)
  have := mix_exact (state_slice h) hq hs hn hn' (by rw [hnq]; exact hρ)
  rwa [he,hnq] at this

theorem canonical_hard (u : Repulsion) {ψ : Wave (Site L)} (h : Fits .hard ψ)
    (hu : ‖ψ‖ = 1) {n : ℝ} (hn : 0 < n) (hn' : n < 1) (hρ : n ≤ mass ψ / volume L) :
    reduced u n ≤ kinetic ψ / volume L + 100 / L := by
  have hm : mass ψ / volume L ≤ 1 := by
    rw [div_le_one (volume_pos L)]
    simpa [volume,sq] using mass_le h hu
  have he := canonical_trial (h.of_hard u) hu hn hn' hρ
  rw [h.form] at he
  exact he.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num) hm) (by positivity)))

theorem trial_pointwise (u : Repulsion) {ψ : Wave (Site L)} (h : Fits .hard ψ)
    (hu : ‖ψ‖ = 1) {n : ℝ} (hn : 0 < n) (hn' : n < 1)
    (hρ : ∀ x, n ≤ ‖ann x ψ‖ ^ 2) {C : ℝ} (hC : ∀ x, ‖ga x ψ‖ ^ 2 ≤ C) :
    reduced u n ≤ C + 100 / L := by
  have hm : n ≤ mass ψ / volume L := by
    rw [le_div_iff₀ (volume_pos L)]
    simpa [mass,volume,sq,mul_comm] using sum_le_sum (s := univ) (fun x _ => hρ x)
  refine (canonical_hard u h hu hn hn' hm).trans (add_le_add ?_ le_rfl)
  rw [div_le_iff₀ (volume_pos L)]
  simpa [kinetic,volume,sq,mul_comm] using sum_le_sum (s := univ) (fun x _ => hC x)

end Moat
