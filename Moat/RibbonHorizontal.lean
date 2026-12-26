module

public import Moat.FiberSum
public import Moat.LZSecond

/-! # Partition by the four horizontal coordinate ranges for either ordinate sign
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ribbon

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber

theorem y_repr (e : Arc) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    (arc e z).2 = Contour.sign e.2.2 * arccos (1 - cos (chart e z)) := by
  rw [chart,Tube.first_cos e hz]
  rcases e with ⟨b,s,t⟩
  cases b <;> simp [arc,act,xangle,yangle]

theorem distinct {e d : Arc} (he : x ∈ span e) (hd : x ∈ span d) (hs : e.2.2 = d.2.2) : e = d := by
  obtain ⟨z,hz,rfl⟩ := he
  obtain ⟨u,hu,he⟩ := hd
  refine (arc_injective hz hu (Prod.ext he.symm ?_)).1
  rw [y_repr e hz,y_repr d hu,he,hs]

theorem span_range (e : Arc) : span e ⊆ Set.Icc (-π) π := by
  rintro _ ⟨z,hz,rfl⟩
  exact abs_le.mp (arc_mem e (Set.Ioo_subset_Icc_self hz)).1

theorem branch_cover (hx : x ∉ edges) (hx' : x ∈ Set.Icc (-π) π)
    (hc : cos x ∈ Set.Ioo (0:ℝ) 1) (s : Bool) : ∃ e, x ∈ span e ∧ e.2.2 = s := by
  have hq : (x,arccos (1-cos x)) ∈ curve := by
    refine ⟨abs_le.mpr hx',?_,?_⟩
    · rw [abs_of_nonneg (arccos_nonneg _)]
      exact arccos_le_pi _
    · change cos x + cos (arccos (1-cos x)) - 1 = 0
      rw [cos_arccos (by linarith [hc.2]) (by linarith [hc.1])]
      ring
  obtain ⟨d,z,hz,he⟩ := Contour.cover hq
  have h₀ : chart d z = x := congrArg Prod.fst he
  have hz' : z ∈ Set.Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hz.1 ?_,lt_of_le_of_ne hz.2 ?_⟩
    · intro h
      exact hx (Or.inl ⟨d,h.symm ▸ h₀⟩)
    · intro h
      exact hx (Or.inr ⟨d,h ▸ h₀⟩)
  exact ⟨(d.1,d.2.1,s),⟨z,hz',h₀⟩,rfl⟩

theorem count {H : Bool → ℝ → ℝ} (hx : x ∉ edges) (hx' : x ∈ Set.Icc (-π) π)
    (hz : cos x ∉ Set.Ioo (0:ℝ) 1 → ∀ s, H s x = 0) :
    ∑ e : Arc, (span e).indicator (H e.2.2) x = H false x + H true x := by
  by_cases h : cos x ∈ Set.Ioo (0:ℝ) 1
  · obtain ⟨e,he,hs⟩ := branch_cover hx hx' h false
    obtain ⟨d,hd,ht⟩ := branch_cover hx hx' h true
    have hne : e ≠ d := fun hh => by subst d;simp [hs] at ht
    rw [←sum_subset (subset_univ ({e,d} : Finset Arc)) ?_,sum_pair hne,
      Set.indicator_of_mem he,Set.indicator_of_mem hd,hs,ht]
    intro i _ hi
    apply Set.indicator_of_notMem
    intro hu
    cases he' : i.2.2
    · exact hi (mem_insert.mpr (Or.inl (distinct hu he (he'.trans hs.symm))))
    · exact hi (mem_insert.mpr (Or.inr (mem_singleton.mpr (distinct hu hd (he'.trans ht.symm)))))
  · simp [Set.indicator,hz h]

end Ribbon
end Moat
