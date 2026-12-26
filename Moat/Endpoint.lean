module

public import Moat.Partitions

/-! # Recovering the hard endpoint from bulk contact and a local kinetic estimate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Filter Topology Real
open scoped ComplexConjugate InnerProductSpace

open Contour
namespace Contact

variable {u : Coupling} {C n : ℝ}

def load {u : Coupling} (s : Family u) (p : Index) :=
  Crush.force (s p).val / volume p.2.1.val / scale p.1

def contrast (u : Coupling) (n : ℝ) := (reduced .hard n - reduced (rep u) n) / scale n

/-- On boxes of density at least n, charge restoration costs at most 18 P. -/
theorem project_box (s : Family u) {b : Box} (hn : 0 < n) (hn' : n < 1)
    (hl : n ≤ density b.1.val b.2) (hc : 2*b.2 ≤ b.1.val^2) (hs : 0 < scale n) :
    (reduced .hard n - value (rep u) (n,b)) / scale n ≤ load s (n,b) / (u.val/2) +
      27 * response s (n,b) + (100 * density b.1.val b.2 / b.1.val) / scale n := by
  have h := (s (n,b)).property
  have he := Crush.with_force h.1 hn hn' hl hc (half_pos u.property)
  have ha := mul_le_mul_of_nonneg_right (Crush.price_le hc) (pairs_nonneg (s (n,b)).val)
  have h₁ : volume b.1.val * reduced .hard n ≤ ground (rep u) b.1.val b.2 +
      Crush.force (s (n,b)).val / (u.val/2) + 27 * pairs (s (n,b)).val + 100*b.2/b.1.val := by
    have hf := h.2
    simp only [form,show (rep u).strength = u.val from rfl] at hf
    linarith only [he,ha,hf]
  change (reduced .hard n - box (rep u) b.1.val b.2) / scale n ≤
      Crush.force (s (n,b)).val / volume b.1.val / scale n / (u.val/2) +
      27 * (pairs (s (n,b)).val / volume b.1.val / scale n) + _
  rw [box_val,density,div_right_comm _ (scale n),
    ←mul_div_assoc 27,← add_div,← add_div,div_le_div_iff_of_pos_right hs,
    div_right_comm _ (volume _),←mul_div_assoc 27,←add_div,←mul_div_assoc 100,
    div_right_comm _ (volume _),←add_div,sub_le_iff_le_add,←add_div,
    le_div_iff₀ (volume_pos _),mul_comm]
  exact h₁.trans_eq (by ring)

theorem project_bulk (s : Family u) (hn : 0 < n) (hn' : n < 1/2) (hs : 0 < scale n)
    {B : ℝ} (h : ∀ᶠ b in boxes n, load s (n,b) / (u.val/2) + 27*response s (n,b) ≤ B) :
    contrast u n ≤ B := by
  have he := (box_limit (rep u) hn (by linarith)).comp (upper_tendsto hn)
  have hv := ((Crush.above_limit hn).const_mul 100).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := (hv.div_const (scale n)).const_add B
  rw [zero_div,add_zero] at ht
  refine le_of_tendsto_of_tendsto ((he.const_sub (reduced .hard n)).div_const (scale n))
    (ht.comp (tendsto_add_atTop_nat 1)) ?_
  filter_upwards [(upper_tendsto hn).eventually h,
      (tendsto_add_atTop_nat 1).eventually (Crush.above_small hn hn')] with j hj hc
  have : NeZero (j+1) := ⟨j.succ_ne_zero⟩
  exact (project_box s (b := upperBoxes n j) hn (by linarith) (Crush.above_lt n _).le hc.2 hs).trans
    (add_le_add hj le_rfl)

theorem half_small : ∀ᶠ n in 𝓝[>] (0:ℝ), 0 < n ∧ n < 1/2 ∧ 0 < scale n := by
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [self_mem_nhdsWithin,hi.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),
    (outer_iff (P := fun x => 0 < scale x)).mp positive] with n h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem project_dilute (hc : Spec.AF3) (s : Family u) (h : ∀ᶠ p in dilute, load s p ≤ C)
    {B : ℝ} (hb : C/(u.val/2) + 27*(contactD/u.val^2) < B) :
    ∀ᶠ n in 𝓝[>] (0:ℝ), contrast u n ≤ B := by
  have he := (((hc u s).const_mul 27).const_add (C/(u.val/2))).eventually_lt_const hb
  filter_upwards [half_small,eventually_iff.mp (h.and he)] with n hn he'
  refine project_bulk s hn.1 hn.2.1 hn.2.2 (he'.mono fun b h' => ?_)
  exact (add_le_add (div_le_div_of_nonneg_right h'.1 (half_pos u.property).le) le_rfl).trans h'.2.le

theorem finite_contrasts (h : Spec.AF3) (u v : Coupling) :
    Tendsto (fun n => contrast u n - contrast v n) (𝓝[>] 0) (𝓝 (expected u v)) := by
  have ht := (gap_iff zero_lt_one _ _).mpr (finite_of_contact h u v)
  refine ((boxes_to_bulk _ _ _).mp ht).congr' ?_
  exact Eventually.of_forall fun n => by unfold contrast;ring

theorem contrast_nonneg (v : Coupling) : ∀ᶠ n in 𝓝[>] (0:ℝ), 0 ≤ contrast v n := by
  filter_upwards [half_small] with n hn
  exact div_nonneg (sub_nonneg.mpr (reduced_le_hard _ hn.1 (by linarith [hn.2.1]))) hn.2.2.le

theorem endpoint_lower (h : Spec.AF3) (u : Coupling) {x : ℝ}
    (hx : x < contactD/2 * u.val⁻¹) :
    ∀ᶠ n in 𝓝[>] (0:ℝ), x < contrast u n := by
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := (hi.const_sub u.val⁻¹).const_mul (contactD/2)
  rw [sub_zero] at ht
  obtain ⟨t,ht',he⟩ := (eventually_mem_nhdsWithin.and (ht.eventually_const_lt hx)).exists
  have hp : 0 < t := ht'
  let v : Coupling := ⟨t⁻¹,inv_pos.mpr hp⟩
  have h₁ : x < expected u v := by simpa [expected,v] using he
  filter_upwards [(finite_contrasts h u v).eventually_const_lt h₁,contrast_nonneg v]
    with n ha hb
  linarith only [ha,hb]

/-- An upper bound on the projected local force for a choice of ground states
at each fixed coupling. No uniformity in the starting density is requested. -/
def ForceControl : Prop :=
  ∃ C : ℝ, ∀ v : Coupling, ∃ s : Family v, ∀ᶠ p in dilute, load s p ≤ C

theorem endpoint_upper (h : Spec.AF3) (hf : ForceControl) (u : Coupling) {x : ℝ}
    (hx : contactD/2 * u.val⁻¹ < x) :
    ∀ᶠ n in 𝓝[>] (0:ℝ), contrast u n < x := by
  obtain ⟨C,hC⟩ := hf
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := (((hi.const_sub u.val⁻¹).const_mul (contactD/2)).add
    ((hi.const_mul (2*C)).add ((hi.pow 2).const_mul (27*contactD))))
  norm_num at ht
  obtain ⟨t,ht',he⟩ := (eventually_mem_nhdsWithin.and (ht.eventually_lt_const hx)).exists
  have hp : 0 < t := ht'
  let v : Coupling := ⟨t⁻¹,inv_pos.mpr hp⟩
  obtain ⟨s,hs⟩ := hC v
  have h₁ : C/(v.val/2) + 27*(contactD/v.val^2) < x - expected u v := by
    simp only [v,expected,inv_inv,inv_pow,div_inv_eq_mul]
    field_simp
    simp only [one_div]
    linarith only [he]
  obtain ⟨B,h₂,h₃⟩ := exists_between h₁
  filter_upwards [project_dilute h s hs h₂,
    (finite_contrasts h u v).eventually_lt_const (show expected u v < x - B by linarith)] with n hp hq
  linarith only [hp,hq]

theorem hard_end (h : Spec.AF3) (hf : ForceControl) (u : Coupling) :
    Spec.AF14 1 (rep u) .hard := by
  rw [←gap_iff zero_lt_one,boxes_to_bulk]
  simp only [show Repulsion.hard.inverse = 0 by simp [Repulsion.inverse,Repulsion.strength],sub_zero]
  exact tendsto_order.mpr ⟨fun _ => endpoint_lower h u,fun _ => endpoint_upper h hf u⟩

theorem from_contact (h : Spec.AF3) (hf : ForceControl) {γ : ℝ} (hγ : 0 < γ)
    (u v : Repulsion) : Spec.AF14 γ u v := by
  have aux (a : Repulsion) :
      Tendsto (gap a .hard) dilute (𝓝 (contactD/2 * (a.inverse-Repulsion.hard.inverse))) := by
    cases a with
    | hard =>
      unfold gap
      simp only [sub_self,zero_div,mul_zero]
      exact tendsto_const_nhds
    | finite z hz => exact (gap_iff zero_lt_one _ _).mpr (hard_end h hf ⟨z,hz⟩)
  rw [←gap_iff hγ]
  have ht := (aux u).sub (aux v)
  rw [←mul_sub,sub_sub_sub_cancel_right] at ht
  exact ht.congr' (Eventually.of_forall fun p => by unfold gap; ring)

end Contact
end Moat
