module

public import Moat.Secants

/-! # Finite multiplicative partitions recover every finite-coupling contrast from AF3
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Filter Topology Real
open scoped ComplexConjugate InnerProductSpace

open Contour
namespace Contact

variable {u v w : Coupling} {r : ℝ}

def expected (u v : Coupling) := contactD/2 * (u.val⁻¹-v.val⁻¹)

theorem expected_div (u v : Coupling) :
    expected u v = (v.val-u.val)/2 * (contactD / (u.val*v.val)) := by
  have := u.property
  have := v.property
  unfold expected
  field_simp

theorem expected_add (u v w : Coupling) :
    expected u w = expected u v + expected v w := by unfold expected;ring

def Bracket (r : ℝ) (u v : Coupling) : Prop :=
  ∀ᶠ p in dilute, expected u v / r < gap (rep u) (rep v) p ∧
    gap (rep u) (rep v) p < expected u v * r

theorem Bracket.trans (h : Bracket r u v) (h' : Bracket r v w) : Bracket r u w := by
  filter_upwards [h,h'] with p hp hp'
  rw [gap_add (rep u) (rep v),expected_add u v,add_div,add_mul]
  exact ⟨add_lt_add hp.1 hp'.1,add_lt_add hp.2 hp'.2⟩

theorem short (h : Spec.AF3) (hr : 1 < r) (huv : u.val < v.val)
    (hvu : v.val < u.val*r) : Bracket r u v := by
  let s := Classical.choice (familyExists u)
  let t := Classical.choice (familyExists v)
  have hu := u.property
  have hv := v.property
  have hr' : 0 < r := by linarith
  have hd := contactD_pos
  have h₀ : expected u v / r < (v.val-u.val)/2 * (contactD/v.val^2) := by
    rw [expected_div,mul_div_assoc]
    apply mul_lt_mul_of_pos_left _ (by linarith)
    field_simp
    linarith
  have h₁ : (v.val-u.val)/2 * (contactD/u.val^2) < expected u v * r := by
    rw [expected_div,mul_assoc ((v.val-u.val)/2)]
    apply mul_lt_mul_of_pos_left _ (by linarith)
    field_simp
    linarith
  filter_upwards [secant_upper s v,secant_lower u t,
    ((h v t).const_mul ((v.val-u.val)/2)).eventually_const_lt h₀,
    ((h u s).const_mul ((v.val-u.val)/2)).eventually_lt_const h₁] with p ps pt ha hb
  exact ⟨ha.trans_le pt,ps.trans_lt hb⟩

theorem subdivide (h : Spec.AF3) (hr : 1 < r) (huv : u.val < v.val) : Bracket r u v := by
  obtain ⟨a,h₁,h₂⟩ := exists_between hr
  have ha : 0 < a := by linarith
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (v.val/u.val) h₁
  replace hk := (div_lt_iff₀ u.property).mp hk
  induction k generalizing u with
  | zero => rw [pow_zero,one_mul] at hk;linarith
  | succ k ih =>
    have hu := u.property
    have h₃ : u.val < u.val*a := by nlinarith
    have h₄ : u.val*a < u.val*r := by nlinarith
    by_cases hc : u.val*a < v.val
    · let b : Coupling := ⟨u.val*a,mul_pos hu ha⟩
      exact (short h hr (v := b) h₃ h₄).trans (ih (u := b) hc (by
        change v.val < a^k * (u.val*a)
        rw [pow_succ] at hk
        linarith))
    · exact short h hr huv (by linarith)

theorem increasing (h : Spec.AF3) (huv : u.val < v.val) :
    Tendsto (gap (rep u) (rep v)) dilute (𝓝 (expected u v)) := by
  have hi : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  rw [tendsto_order]
  constructor
  · intro x hx
    have ht := (tendsto_const_nhds (x := expected u v)).div hi one_ne_zero
    rw [div_one] at ht
    obtain ⟨r,hr,he⟩ := ((eventually_mem_nhdsWithin).and (ht.eventually_const_lt hx)).exists
    exact (subdivide h hr huv).mono fun _ hp => he.trans hp.1
  · intro x hx
    have ht := hi.const_mul (expected u v)
    rw [mul_one] at ht
    obtain ⟨r,hr,he⟩ := ((eventually_mem_nhdsWithin).and (ht.eventually_lt_const hx)).exists
    exact (subdivide h hr huv).mono fun _ hp => hp.2.trans he

theorem finite_of_contact (h : Spec.AF3) : Spec.FiniteAF14 := by
  intro u v
  rw [← gap_iff zero_lt_one]
  change Tendsto _ _ (𝓝 (expected u v))
  rcases lt_trichotomy u.val v.val with he|he|he
  · exact increasing h he
  · have := Subtype.ext he
    subst v
    unfold gap
    simpa only [expected,sub_self,mul_zero,zero_div] using
      (tendsto_const_nhds (f := dilute) (x := (0:ℝ)))
  · have ht := (increasing h he).neg
    rw [show -expected v u = expected u v by unfold expected;ring] at ht
    exact ht.congr' (Eventually.of_forall fun _ => (gap_neg _ _ _).symm)

theorem contact_of_finite (h : Spec.FiniteAF14) : Spec.AF3 := by
  intro u s
  have hu := u.property
  have h₀ : Tendsto (fun x : ℝ => contactD / (u.val*x)) (𝓝 u.val)
      (𝓝 (contactD / u.val^2)) := by
    rw [sq]
    exact tendsto_const_nhds.div (tendsto_id.const_mul _) (by positivity)
  rw [tendsto_order]
  constructor
  · intro c hc
    have ht : Tendsto (fun x : ℝ => contactD / (u.val*x)) (𝓝[>] u.val)
      (𝓝 (contactD / u.val^2)) := tendsto_nhdsWithin_of_tendsto_nhds h₀
    obtain ⟨x,hx,he⟩ := (eventually_mem_nhdsWithin.and (ht.eventually_const_lt hc)).exists
    have hx' : u.val < x := hx
    let v : Coupling := ⟨x,hu.trans hx'⟩
    have ha := (gap_iff zero_lt_one (rep u) (rep v)).mpr (h u v)
    change Tendsto _ _ (𝓝 (expected u v)) at ha
    rw [expected_div] at ha
    have hh : 0 < (v.val-u.val)/2 := half_pos (sub_pos.mpr hx')
    filter_upwards [ha.eventually_const_lt (mul_lt_mul_of_pos_left he hh),secant_upper s v]
      with p h₁ h₂
    exact lt_of_mul_lt_mul_left (h₁.trans_le h₂) hh.le
  · intro c hc
    have ht : Tendsto (fun x : ℝ => contactD / (u.val*x)) (𝓝[<] u.val)
      (𝓝 (contactD / u.val^2)) := tendsto_nhdsWithin_of_tendsto_nhds h₀
    obtain ⟨x,hx,he⟩ := ((show ∀ᶠ x in 𝓝[<] u.val, x ∈ Set.Ioo (0:ℝ) u.val from
      Ioo_mem_nhdsLT hu).and (ht.eventually_lt_const hc)).exists
    let v : Coupling := ⟨x,hx.1⟩
    have ha := (gap_iff zero_lt_one (rep v) (rep u)).mpr (h v u)
    change Tendsto _ _ (𝓝 (expected v u)) at ha
    rw [expected_div,mul_comm v.val u.val] at ha
    have hh : 0 < (u.val-v.val)/2 := half_pos (sub_pos.mpr hx.2)
    filter_upwards [ha.eventually_lt_const (mul_lt_mul_of_pos_left he hh),secant_lower v s]
      with p h₁ h₂
    exact lt_of_mul_lt_mul_left (h₂.trans_lt h₁) hh.le

theorem contact_iff_finite : Spec.AF3 ↔ Spec.FiniteAF14 :=
  ⟨finite_of_contact,contact_of_finite⟩

end Contact
end Moat
