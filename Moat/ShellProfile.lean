module

public import Moat.ShellPartition
public import Moat.TubeTrial

/-! # A quantitative lower bound for the truncated Cauchy integral
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LogShell

open MeasureTheory Moat.Atlas
variable {x y K : ℝ}

theorem profile_interval (h : x ≤ y) :
    (∫ t in Set.Icc x y, profile t) = arctan y - arctan x := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le h]
  simpa only [profile,add_comm] using integral_one_div_one_add_sq (a:=x) (b:=y)

theorem cut_value (hk : 1 ≤ K) :
    (∫ t in cut K, profile t) = π - 4*arctan K⁻¹ := by
  have h₀ := zero_lt_one.trans_le hk
  have h₁ := inv_pos.mpr h₀
  have h₂ := (inv_le_one_of_one_le₀ hk).trans hk
  have he : cut K = Set.Icc (-K) (-K⁻¹) ∪ Set.Icc K⁻¹ K := by
    ext t
    change ((|t| ≤ K ∧ 1 ≤ K*|t|) ↔
      (-K ≤ t ∧ t ≤ -K⁻¹) ∨ (K⁻¹ ≤ t ∧ t ≤ K))
    rw [← div_le_iff₀' h₀,one_div,abs_le,le_abs]
    constructor
    · rintro ⟨⟨ha,hb⟩,hc|hc⟩
      · exact Or.inr ⟨hc,hb⟩
      exact Or.inl ⟨ha,by linarith⟩
    rintro (⟨ha,hb⟩|⟨ha,hb⟩)
    · exact ⟨⟨ha,by linarith⟩,Or.inr (by linarith)⟩
    exact ⟨⟨by linarith,hb⟩,Or.inl ha⟩
  have hd : Disjoint (Set.Icc (-K) (-K⁻¹)) (Set.Icc K⁻¹ K) :=
    Set.disjoint_left.mpr fun t ht hu => by linarith [ht.2,hu.1]
  rw [he,setIntegral_union hd measurableSet_Icc int_profile.integrableOn int_profile.integrableOn,
    profile_interval (neg_le_neg h₂),profile_interval h₂,arctan_neg,arctan_neg]
  linarith only [arctan_inv_of_pos h₀]

theorem cut_rate (hx : 1 ≤ x) :
    ratio x * π ≤ ∫ t in cut (4*x), profile t := by
  have hp := zero_lt_one.trans_le hx
  rw [cut_value (by linarith)]
  have he := arctan_le_self (show 0 ≤ (4*x)⁻¹ by positivity)
  have ht : 4*(4*x)⁻¹ ≤ (1-ratio x)*π := by
    rw [ratio,show 1-x/(x+1) = 1/(x+1) by field_simp; ring]
    field_simp
    nlinarith [two_le_pi]
  linarith

end LogShell
end Moat
