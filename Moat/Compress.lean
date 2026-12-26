module

public import Moat.CanonicalTrial
public import Moat.Dimer

/-! # Erase sites of occupation at least two, retaining their full classical record
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset
open scoped ComplexConjugate InnerProductSpace

namespace Crush

variable {X : Type}

/-- Keep the full value if the occupation exceeds one. -/
def high (m : Occ X) : Occ X := fun x => if m x ≤ 1 then 0 else m x

def tags (ψ : Wave X) := ψ.support.image high

def part (r : Occ X) : HC.Op X where
  toFun ψ := Finsupp.comapDomain (fun m => m+r) (HC.keep (fun k => high k = r) ψ)
    (add_left_injective r).injOn
  map_add' ψ φ := by ext; simp [Finsupp.comapDomain_apply]
  map_smul' c ψ := by ext; simp [Finsupp.comapDomain_apply]

theorem part_apply (r : Occ X) (ψ : Wave X) (m : Occ X) :
    part r ψ m = if high (m+r) = r then ψ (m+r) else 0 := by
  change HC.keep (fun k => high k = r) ψ (m+r) = _
  rw [HC.keep_apply]

theorem part_mem (r : Occ X) (ψ : Wave X) (m : Occ X) :
    m ∈ (part r ψ).support ↔ m+r ∈ ψ.support ∧ high (m+r) = r := by
  by_cases h : high (m+r) = r <;> simp [Finsupp.mem_support_iff,part_apply,h]

theorem subtract {m r : Occ X} (h : high m = r) : m-r+r = m := by
  ext x
  simp only [←h,high,Pi.add_apply,Pi.sub_apply]
  split <;> omega

theorem part_pos {ψ : Wave X} {r : Occ X} (hr : r ∈ tags ψ) :
    0 < ‖part r ψ‖ := by
  obtain ⟨m,hm,he⟩ := mem_image.mp hr
  have hp : m-r ∈ (part r ψ).support := (part_mem _ _ _).mpr (by rwa [subtract he,and_iff_right hm])
  exact norm_pos_iff.mpr (fun h => by simp [h] at hp)

theorem part_hard (r : Occ X) (ψ : Wave X) : Fits .hard (part r ψ) := by
  intro m hm _ x
  have hx := congrFun ((part_mem _ _ _).mp hm).2 x
  simp only [high,Pi.add_apply] at hx
  split at hx <;> omega

theorem part_norm (r : Occ X) (ψ : Wave X) :
    ‖part r ψ‖^2 = ∑ m ∈ ψ.support with high m = r, ‖ψ m‖^2 := by
  rw [norm_ket_sq]
  refine sum_bij (fun m _ => m+r) (fun m hm => mem_filter.mpr ((part_mem _ _ _).mp hm))
    (fun _ _ _ _ he => add_right_cancel he) ?_ ?_
  · intro m hm
    have hh := mem_filter.mp hm
    exact ⟨m-r,(part_mem _ _ _).mpr (by rw [subtract hh.2];exact hh),subtract hh.2⟩
  · intro m hm
    rw [part_apply,ite_eq_left ((part_mem _ _ _).mp hm).2]

theorem weighted (ψ : Wave X) (f : Occ X → ℝ) :
    ∑ r ∈ tags ψ, f r * ‖part r ψ‖^2 = ∑ m ∈ ψ.support, f (high m) * ‖ψ m‖^2 := by
  rw [←sum_fiberwise_of_maps_to (s := ψ.support) (fun m hm => mem_image_of_mem high hm)]
  refine sum_congr rfl fun r _ => ?_
  rw [part_norm,mul_sum]
  exact sum_congr rfl fun m hm => by rw [(mem_filter.mp hm).2]

theorem split_norm (ψ : Wave X) : ∑ r ∈ tags ψ, ‖part r ψ‖^2 = ‖ψ‖^2 := by
  simpa only [one_mul,←norm_ket_sq] using weighted ψ (fun _ => 1)

theorem split_le (ψ : Wave X) (s : Finset (Occ X)) :
    ∑ r ∈ s, ‖part r ψ‖^2 ≤ ‖ψ‖^2 := by
  have h : ∑ r ∈ tags ψ ∪ s, ‖part r ψ‖^2 = ‖ψ‖^2 := by
    rw [norm_ket_sq,←sum_fiberwise_of_maps_to (s := ψ.support)
      (fun m hm => mem_union_left s (mem_image_of_mem high hm))]
    exact sum_congr rfl (fun r _ => part_norm r ψ)
  rw [← h]
  exact sum_le_sum_of_subset_of_nonneg subset_union_right (fun _ _ _ => sq_nonneg _)

theorem high_add (x : X) (r m : Occ X) :
    high (m+r+atom x) = r ↔ high (m+r) = r ∧ (m+r) x = 0 := by
  constructor
  · intro h
    have hx := congrFun h x
    simp only [high,Pi.add_apply,atom_self] at hx
    have he : m x + r x = 0 := by split at hx <;> omega
    refine ⟨?_,he⟩
    ext y
    by_cases hy : y = x
    · subst y; simp [high,show m x = 0 by omega,show r x = 0 by omega]
    · simpa [high,hy] using congrFun h y
  · rintro ⟨h,he⟩
    ext y
    by_cases hy : y = x
    · subst y
      simp only [Pi.add_apply] at he
      simp [high,show m x = 0 by omega,show r x = 0 by omega]
    · simpa [high,hy] using congrFun h y

theorem part_erase (r : Occ X) (x : X) (ψ : Wave X) :
    ann x (part r ψ) = part r (HC.erase x ψ) := by
  ext m
  simp only [ann_apply,part_apply,HC.erase_apply,HC.empty_apply,
    add_right_comm m (atom x) r, high_add]
  by_cases hm : (m+r) x = 0
  · have hzero : m x = 0 := by simp only [Pi.add_apply] at hm;omega
    simp [hm,hzero]
  · simp only [hm,and_false,ite_false,mul_zero,ite_self]

theorem source {ψ : Wave X} {r : Occ X} (hr : r ∈ tags ψ) : ∃ m ∈ ψ.support, high m = r :=
  mem_image.mp hr

variable [Fintype X] {ψ : Wave X} {N : ℕ}

theorem count {r : Occ X} (hn : Fixed N ψ) (hr : r ∈ tags ψ) :
    number r ≤ N := by
  obtain ⟨m,hm,he⟩ := source hr
  have ha := hn m hm
  rw [←subtract he,number_add] at ha
  omega

theorem part_fixed (r : Occ X) (hn : Fixed N ψ) :
    Fixed (N - number r) (part r ψ) := by
  intro m hm
  have h := hn _ ((part_mem _ _ _).mp hm).1
  rw [number_add] at h
  omega

theorem lost (ψ : Wave X) :
    ∑ r ∈ tags ψ, (number r : ℝ) * ‖part r ψ‖^2 ≤ pairs ψ := by
  rw [weighted ψ (fun r => (number r : ℝ))]
  simp only [pairs,double_norm_sq,number,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun x _ => sum_le_sum fun m _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simp only [high]
  split
  · rename_i hx
    interval_cases m x <;> norm_num
  · rename_i hx
    have : 2 ≤ (m x : ℝ) := by exact_mod_cast (show 2 ≤ m x by omega)
    nlinarith

variable {L : ℕ} [NeZero L]

def clean (ψ : Wave (Site L)) := ∑ x, ‖stencil (fun i => HC.erase i ψ) x‖^2

theorem split_kinetic (ψ : Wave (Site L)) :
    ∑ r ∈ tags ψ, kinetic (part r ψ) ≤ clean ψ := by
  simp only [kinetic,clean,ga_apply,part_erase,HC.stencil_map]
  rw [sum_comm]
  exact sum_le_sum fun x _ => split_le _ _

end Crush
end Moat
