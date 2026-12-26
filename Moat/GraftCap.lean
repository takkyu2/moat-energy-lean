module

public import Moat.Graft
public import Moat.CanonicalTrial

/-! # Particle-number cutoffs and norm estimates for finite polynomials
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Graft
open Moat.Bath
variable {X Y : Type} [Fintype X] [Fintype Y] {d e j L : ℕ} [NeZero L]
    {u v w : Wave X} {x y : X} {a b c t : ℝ}


def Cap (d : ℕ) (u : Wave X) : Prop := ∀ m ∈ u.support, number m ≤ d

theorem cap_fixed (h : Fixed d u) : Cap d u := fun m hm => (h m hm).le

theorem Cap.mono (h : Cap d u) (he : d ≤ e) : Cap e u := fun m hm => (h m hm).trans he

theorem Cap.add (h : Cap d u) (k : Cap d v) : Cap d (u+v) := by
  intro m hm
  rcases mem_union.mp (Finsupp.support_add hm) with hl|hr
  · exact h m hl
  · exact k m hr

theorem Cap.smul (h : Cap d u) (a : ℂ) : Cap d (a • u) :=
  fun m hm => h m (Finsupp.support_smul hm)

theorem Cap.drop (h : Cap d u) (x : X) (m) (hm : m ∈ (ann x u).support) :
    number m + 1 ≤ d := by
  rw [Finsupp.mem_support_iff,ann_apply] at hm
  simpa only [number_add,number_atom] using h (m+atom x)
    (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hm))

theorem Cap.lower (h : Cap (d+1) u) (x : X) : Cap d (ann x u) :=
  fun m hm => Nat.le_of_succ_le_succ (h.drop x m hm)

theorem Cap.empty (h : Cap 0 u) (x : X) : ann x u = 0 := by
  ext m
  exact Finsupp.notMem_support_iff.mp (fun hm => Nat.not_succ_le_zero _ (h.drop x m hm))

theorem Cap.mass_le (h : Cap d u) : mass u ≤ d*‖u‖^2 := by
  rw [mass,total_number,norm_ket_sq,mul_sum]
  exact sum_le_sum fun m hm => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (h m hm)) (sq_nonneg _)

omit [Fintype X] in
theorem component_le (u : Wave X) (m : Occ X) : ‖u m‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  by_cases hm : m ∈ u.support
  · rw [norm_ket_sq]
    exact single_le_sum (f:=fun i => ‖u i‖^2) (fun _ _ => sq_nonneg _) hm
  · simp [Finsupp.notMem_support_iff.mp hm]

theorem norm_mass (u : Wave X) : ‖u‖^2 ≤ ‖u 0‖^2 + mass u := by
  let f (m : Occ X) := if m = 0 then ‖u m‖^2 else 0
  have hs : ∑ m ∈ u.support, f m ≤ ‖u 0‖^2 := by
    simp only [f,sum_ite_eq']
    split
    · exact le_rfl
    · exact sq_nonneg _
  refine le_trans ?_ (add_le_add_left hs _)
  rw [norm_ket_sq,mass,total_number,←sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  by_cases hm : m = 0
  · simp [f,hm]
  have hp : number m ≠ 0 := by
    intro he
    apply hm
    ext i
    simpa [he] using count_le_number m i
  simp only [f,ite_eq_right hm,zero_add]
  exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)

end Graft
end Moat
