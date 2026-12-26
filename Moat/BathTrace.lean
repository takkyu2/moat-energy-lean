module

public import Moat.BathDilation

/-! # Partial trace over the unobserved summand of a finite one-particle space
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bath
variable {X Y Z I : Type} [Fintype Y] [Fintype Z] [Fintype I]
    {L N M : ℕ} [NeZero L] {u : Repulsion} {n μ U : ℝ}
    {ψ φ : Wave (Site L)}


def ancilla (m : Occ (X ⊕ Y)) : Occ Y := fun y => m (.inr y)
def labels (χ : Wave (X ⊕ Y)) := χ.support.image ancilla

omit [Fintype Y] in
theorem elim_inj (r : Occ Y) : Function.Injective (fun m : Occ X => Sum.elim m r) := by
  intro m n h
  exact funext fun x => congrFun h (.inl x)

def trace (r : Occ Y) : Wave (X ⊕ Y) →ₗ[ℂ] Wave X where
  toFun χ := Finsupp.comapDomain (fun m => Sum.elim m r) χ (elim_inj r).injOn
  map_add' χ φ := by ext; simp [Finsupp.comapDomain_apply]
  map_smul' c χ := by ext; simp [Finsupp.comapDomain_apply]

omit [Fintype Y] in
theorem trace_apply (r : Occ Y) (χ : Wave (X ⊕ Y)) (m : Occ X) :
    trace r χ m = χ (Sum.elim m r) := rfl

omit [Fintype Y] in
theorem trace_ann (r : Occ Y) (χ : Wave (X ⊕ Y)) (x : X) :
    trace r (ann (.inl x) χ) = ann x (trace r χ) := by
  ext m
  have ha : Sum.elim m r + atom (.inl x) = Sum.elim (m+atom x) r := by
    ext i; cases i <;> simp [atom]
  rw [trace_apply,ann_apply,ha,ann_apply,trace_apply]
  rfl

theorem trace_sq (r : Occ Y) (χ : Wave (X ⊕ Y)) :
    ‖trace r χ‖^2 = ∑ m ∈ χ.support with ancilla m = r, ‖χ m‖^2 := by
  rw [norm_ket_sq]
  refine sum_bij (fun m _ => Sum.elim m r) ?_ (fun _ _ _ _ hh => elim_inj r hh) ?_ (fun _ _ => rfl)
  · intro m hm
    rw [Finsupp.mem_support_iff,trace_apply] at hm
    exact mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hm,rfl⟩
  · intro m hm
    obtain ⟨hp,he⟩ := mem_filter.mp hm
    have hh : Sum.elim (fun x => m (.inl x)) r = m := by
      subst r
      ext i; cases i <;> rfl
    exact ⟨_,Finsupp.mem_support_iff.mpr (by rw [trace_apply,hh];exact Finsupp.mem_support_iff.mp hp),hh⟩

theorem sum_trace (χ : Wave (X ⊕ Y)) :
    ∑ r ∈ labels χ, ‖trace r χ‖^2 = ‖χ‖^2 := by
  simp_rw [trace_sq]
  exact (sum_fiberwise_of_maps_to (s := χ.support)
    (t := labels χ) (g := ancilla) (fun m hm => mem_image_of_mem _ hm) (fun m => ‖χ m‖^2)).trans
      (norm_ket_sq _).symm

theorem sum_on (s : Finset (Occ Y)) (χ : Wave (X ⊕ Y))
    (h : ∀ r ∉ s, trace r χ = 0) :
    ∑ r ∈ s, ‖trace r χ‖^2 = ‖χ‖^2 := by
  refine Eq.trans ?_ (sum_trace χ)
  refine sum_congr_of_eq_on_inter (fun r _ hs => ?_) (fun r _ hs => ?_) (fun _ _ _ => rfl)
  · have hz : trace r χ = 0 := by
      ext m
      rw [trace_apply,Finsupp.zero_apply]
      by_contra he
      exact hs (mem_image.mpr ⟨Sum.elim m r,Finsupp.mem_support_iff.mpr he,rfl⟩)
    simp [hz]
  · simp [h r hs]

theorem trace_zero {χ : Wave (X ⊕ Y)} {r : Occ Y}
    (hr : r ∉ labels χ) : trace r χ = 0 := by
  ext m
  rw [trace_apply,Finsupp.zero_apply]
  by_contra he
  exact hr (mem_image.mpr ⟨Sum.elim m r,Finsupp.mem_support_iff.mpr he,rfl⟩)

end Bath
end Moat
