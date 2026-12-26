module

public import Moat.Leading

/-! # AF14 as an equivalent comparison problem for the interaction-dependent term
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour
namespace Dilute

variable {γ n : ℝ} {u v : Repulsion}

def contrast (γ : ℝ) (u v : Repulsion) (n : ℝ) :=
  (energy γ v n - energy γ u n) / (γ * diluteScale n / ell n)

def adjusted (n : ℝ) := twiceLog n / ell n * √(twiceLog n / ell n)

theorem adjusted_limit : Tendsto adjusted (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun n => twiceLog n / ell n) (𝓝[>] 0) (𝓝 1) := by
    have ht := log_ell_div.const_add 1
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards [small] with n hn
    rw [twiceLog,add_div,div_self (zero_lt_one.trans hn.2.2).ne']
  have ht := h.mul h.sqrt
  rw [sqrt_one,mul_one] at ht
  exact ht

theorem adjusted_pos (hl : 1 < ell n) : 0 < adjusted n := by
  have h := twice_pos hl
  have h' := zero_lt_one.trans hl
  unfold adjusted
  positivity

theorem contrast_identity (hγ : 0 < γ) (u v : Repulsion) (hn : 0 < n) (hl : 1 < ell n) :
    contrast γ u v n * adjusted n = additiveCoeff γ v n - additiveCoeff γ u n := by
  have h := twice_pos hl
  have h' := zero_lt_one.trans hl
  rw [contrast,adjusted,sqrt_div h.le,additiveCoeff,additiveCoeff,diluteScale,E₁,E₀]
  field_simp
  ring

theorem coeff_sub (u v : Repulsion) :
    constantTerm v - constantTerm u = contactD/2 * (u.inverse-v.inverse) := by
  unfold constantTerm
  ring

theorem af14_iff (hγ : 0 < γ) (u v : Repulsion) :
    Spec.AF14 γ u v ↔ Tendsto (fun n => additiveCoeff γ v n - additiveCoeff γ u n)
      (𝓝[>] 0) (𝓝 (constantTerm v - constantTerm u)) := by
  rw [coeff_sub]
  change Tendsto (contrast γ u v) _ _ ↔ _
  constructor
  · intro h
    have ht := h.mul adjusted_limit
    rw [mul_one] at ht
    exact ht.congr' (small.mono fun n hn => contrast_identity hγ u v hn.1 hn.2.2)
  · intro h
    have ht := h.div adjusted_limit one_ne_zero
    rw [div_one] at ht
    refine ht.congr' ?_
    filter_upwards [small] with n hn
    exact (div_eq_iff (adjusted_pos hn.2.2).ne').mpr
      (contrast_identity hγ u v hn.1 hn.2.2).symm

theorem af14_of_additive (hγ : 0 < γ) (hu : Spec.Additive γ u) (hv : Spec.Additive γ v) :
    Spec.AF14 γ u v :=
  (af14_iff hγ u v).mpr (hv.sub hu)

theorem additive_of_comparison (hγ : 0 < γ) (hv : Spec.Additive γ v) (h : Spec.AF14 γ u v) :
    Spec.Additive γ u := by
  change Tendsto (additiveCoeff γ v) _ (𝓝 (constantTerm v)) at hv
  have ht := hv.sub ((af14_iff hγ u v).mp h)
  rw [sub_sub_cancel] at ht
  exact ht.congr' (Eventually.of_forall fun _ => sub_sub_cancel _ _)

theorem af14_of_mk (hγ : 0 < γ) (hu : Spec.MK1 γ u) (hv : Spec.MK1 γ v) :
    Spec.AF14 γ u v :=
  af14_of_additive hγ (additive_of_mk hγ hu) (additive_of_mk hγ hv)

theorem additive_unit (hγ : 0 < γ) (u : Repulsion) : Spec.Additive γ u ↔ Spec.Additive 1 u := by
  unfold Spec.Additive
  simp only [energy,mul_div_cancel_left₀ _ hγ.ne',one_mul,div_one]

theorem mk_reduction :
    Spec.MK ↔ Spec.Additive 1 .hard ∧ ∀ u, Spec.AF14 1 u .hard := by
  constructor
  · intro h
    have hm := h.2.2.2 1 zero_lt_one
    exact ⟨additive_of_mk zero_lt_one (hm .hard),fun u => af14_of_mk zero_lt_one (hm u) (hm .hard)⟩
  · rintro ⟨hh,h⟩
    exact ⟨LZ.lz1,LZ.lz2,LZ.lz3,fun γ hγ u => mk_of_additive hγ ((additive_unit hγ u).mpr
      (additive_of_comparison zero_lt_one hh (h u)))⟩

end Dilute
end Moat
