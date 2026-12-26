module

public import Moat.Model
public import Mathlib.Tactic.Module

/-! # Hard-core creation and empty-site projection
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {X : Type}

abbrev Op (X : Type) := Module.End ℂ (Wave X)

/-- Orthogonal projection on configurations satisfying a predicate. -/
def keep (p : Occ X → Prop) : Op X where
  toFun := Finsupp.filter p
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem keep_apply (p : Occ X → Prop) (ψ : Wave X) (m : Occ X) :
    keep p ψ m = if p m then ψ m else 0 := Finsupp.filter_apply _ _ _

theorem keep_norm (p : Occ X → Prop) (ψ : Wave X) : ‖keep p ψ‖ ≤ ‖ψ‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_ket_sq,norm_ket_sq]
  change ∑ m ∈ (ψ.filter p).support, ‖(ψ.filter p) m‖ ^ 2 ≤ _
  rw [Finsupp.support_filter]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset p ψ.support)
    (fun _ _ _ => sq_nonneg _))
  exact sum_le_sum fun m hm => by rw [Finsupp.filter_apply,ite_eq_left (mem_filter.mp hm).2]

theorem keep_basis (p : Occ X → Prop) (m : Occ X) :
    keep p (basisKet m) = if p m then basisKet m else 0 := by
  ext k
  by_cases h : m = k
  · subst k
    by_cases hp : p m <;> simp [keep_apply,hp]
  · by_cases hp : p m <;> simp [keep_apply,hp,basisKet,h]

def empty (x : X) : Op X := keep (fun m => m x = 0)
def create (x : X) : Op X := cre x * empty x
def erase (x : X) : Op X := empty x * ann x

theorem empty_apply (x : X) (ψ : Wave X) (m : Occ X) :
    empty x ψ m = if m x = 0 then ψ m else 0 := by
  by_cases h : m x = 0 <;> simp [empty,keep_apply,h]

theorem create_apply (x : X) (ψ : Wave X) :
    create x ψ = cre x (empty x ψ) := rfl

theorem erase_apply (x : X) (ψ : Wave X) :
    erase x ψ = empty x (ann x ψ) := rfl

theorem create_basis (x : X) (m : Occ X) :
    create x (basisKet m) = if m x = 0 then basisKet (m+atom x) else 0 := by
  rw [create_apply,empty,keep_basis]
  by_cases h : m x = 0 <;> simp [h]

theorem empty_add (x : X) (ψ : Wave X) (m : Occ X) :
    empty x ψ (m + atom x) = 0 := by simp [empty_apply]

theorem empty_twice (x : X) (ψ : Wave X) : empty x (empty x ψ) = empty x ψ := by
  ext m; by_cases h : m x = 0 <;> simp [empty_apply,h]

theorem create_empty (x : X) (ψ : Wave X) : create x (empty x ψ) = create x ψ := by
  simp only [create_apply,empty_twice]

theorem empty_create (x : X) (ψ : Wave X) : empty x (create x ψ) = 0 := by
  rw [ket_expansion ψ,map_sum,map_sum]
  exact sum_eq_zero fun m _ => by
    by_cases h : m x = 0 <;> simp [create_basis, h,empty,keep_basis]

theorem empty_create_ne {x y : X} (h : x ≠ y) (ψ : Wave X) :
    empty x (create y ψ) = create y (empty x ψ) := by
  rw [ket_expansion ψ,map_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun m _ => ?_
  by_cases hx : m x = 0 <;> by_cases hy : m y = 0 <;>
    simp [create_basis,empty,keep_basis,hx,hy,h]

theorem create_comm (x y : X) (ψ : Wave X) :
    create x (create y ψ) = create y (create x ψ) := by
  by_cases h : x = y
  · subst y; rfl
  rw [ket_expansion ψ,map_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun m _ => ?_
  by_cases hx : m x = 0 <;> by_cases hy : m y = 0 <;>
    simp [create_basis,hx,hy,h,Ne.symm h,add_right_comm m (atom y) (atom x)]

theorem create_twice (x : X) (ψ : Wave X) : create x (create x ψ) = 0 := by
  rw [create_apply,empty_create,map_zero]

theorem ann_create (x : X) (ψ : Wave X) : ann x (create x ψ) = empty x ψ := by
  rw [create_apply,ann_cre_same]
  have h : ann x (empty x ψ) = 0 := by ext m; simp [ann_apply,empty_add]
  rw [h,map_zero,zero_add]

theorem ann_empty_ne {x y : X} (h : x ≠ y) (ψ : Wave X) :
    ann x (empty y ψ) = empty y (ann x ψ) := by
  ext m
  by_cases hm : m y = 0 <;> simp [empty_apply,ann_apply,hm,h.symm]

theorem ann_create_ne {x y : X} (h : x ≠ y) (ψ : Wave X) :
    ann x (create y ψ) = create y (ann x ψ) := by
  rw [create_apply,ann_cre_diff h,ann_empty_ne h,create_apply]

theorem erase_create (x y : X) (ψ : Wave X) :
    erase x (create y ψ) = (if x = y then empty x ψ else 0) +
      empty x (create y (erase x ψ)) := by
  by_cases h : x = y
  · subst y
    simp [erase_apply,ann_create,empty_create,empty_twice]
  simp [erase_apply,ann_create_ne h,empty_create_ne h,empty_twice,h]

theorem empty_erase (x : X) (ψ : Wave X) : empty x (erase x ψ) = erase x ψ :=
  empty_twice _ _

theorem create_norm (x : X) (ψ : Wave X) : ‖create x ψ‖ ≤ ‖ψ‖ := by
  have he : ‖create x ψ‖ ^ 2 = ‖empty x ψ‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ) (empty x ψ)]
    rw [create_apply,cre_adj,←create_apply,ann_create]
  exact (le_of_sq_le_sq he.le (norm_nonneg _)).trans (keep_norm _ _)

def project (X : Type) : Op X := keep (Allowed .hard)

theorem project_fits (ψ : Wave X) : Fits .hard (project X ψ) := by
  intro m hm
  change m ∈ (ψ.filter (Allowed .hard)).support at hm
  simp only [Finsupp.support_filter,mem_filter] at hm
  exact hm.2

theorem project_norm (ψ : Wave X) : ‖project X ψ‖ ≤ ‖ψ‖ := keep_norm _ _

theorem project_id {ψ : Wave X} (h : Fits .hard ψ) : project X ψ = ψ := by
  ext m
  rw [project,keep_apply]
  split
  · rfl
  · rename_i hn
    exact Eq.symm (by_contra fun he => hn (h m (Finsupp.mem_support_iff.mpr he)))

theorem allow_insert (x : X) (m : Occ X) :
    Allowed .hard (m + atom x) ↔ Allowed .hard m ∧ m x = 0 := by
  constructor
  · intro h
    exact ⟨fun _ y => le_trans (Nat.le_add_right _ _) (h rfl y),by simpa using h rfl x⟩
  · rintro ⟨h,hx⟩ _ y
    by_cases hy : y = x
    · subst y; simp [hx]
    · simpa [hy] using h rfl y

theorem project_cre (x : X) (ψ : Wave X) :
    project X (cre x ψ) = create x (project X ψ) := by
  rw [ket_expansion ψ,map_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun m _ => ?_
  by_cases hx : m x = 0 <;> by_cases hm : Allowed .hard m <;>
    simp [project,keep_basis,create_basis,allow_insert,hx,hm]

theorem create_fits {ψ : Wave X} (h : Fits .hard ψ) (x : X) : Fits .hard (create x ψ) := by
  have hh := project_fits (cre x ψ)
  rwa [project_cre,project_id h] at hh

theorem ann_fits {ψ : Wave X} (h : Fits .hard ψ) (x : X) : Fits .hard (ann x ψ) := by
  intro m hm
  rw [Finsupp.mem_support_iff,ann_apply] at hm
  exact ((allow_insert x m).mp (h _ (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hm)))).1

theorem ann_empty {ψ : Wave X} (h : Fits .hard ψ) (x : X) :
    empty x (ann x ψ) = ann x ψ := by
  ext m
  rw [empty_apply]
  split
  · rfl
  · rename_i hn
    symm
    by_contra hm
    rw [ann_apply] at hm
    exact hn ((allow_insert x m).mp (h _ (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hm)))).2

theorem empty_eq {ψ : Wave X} (h : Fits .hard ψ) (x : X) :
    empty x ψ = ψ - create x (ann x ψ) := by
  rw [create_apply,ann_empty h]
  ext m
  rw [empty_apply,Finsupp.sub_apply,cre_ann_apply]
  by_cases hm : ψ m = 0
  · simp [hm]
  have hl := h m (Finsupp.mem_support_iff.mpr hm) rfl x
  rcases Nat.eq_zero_or_pos (m x) with h0|hp
  · simp [h0]
  · simp [show m x = 1 by omega]

theorem ann_norm {ψ : Wave X} (h : Fits .hard ψ) (x : X) : ‖ann x ψ‖ ≤ ‖ψ‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [ann_norm_sq,norm_ket_sq]
  exact sum_le_sum fun m hm => mul_le_of_le_one_left (sq_nonneg _)
    (by exact_mod_cast h m hm rfl x)

end HC
end Moat
