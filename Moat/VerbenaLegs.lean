module

public import Moat.VerbenaDebit

/-! # From zero to three local annihilations on the input
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Verbena

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

open Moat.Skein (Ax strip loss loss_pos price shift_price negative negative_eq negative_pair in_valid)
variable {A : Symbol L I}


def positive (L : ℕ) : List (Skein.Index L) :=
  [(ex L,0,0),(ey L,0,0),(0,ex L,0),(0,ey L,0),(0,0,ex L),(0,0,ey L)]

theorem out_valid (L : ℕ) [NeZero L] : ∀ h ∈ positive L, Out h := by
  intro h hh
  simp only [positive,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Out,Skein.Step,Skein.Out,Ax,Prod.ext_iff]

theorem positive_eq (d : ℝ) (j : Index L) :
    gain d (positive L) j = Twill.weight d j.2.1*Twill.weight d j.2.2.1*Twill.weight d j.2.2.2 := by
  simp only [gain,positive,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    boost,Skein.zero_phase,one_mul,mul_one,Twill.weight,handle,factor,norm_mul,mul_pow]
  ring

def burden (d : ℝ) (j : Index L) := Twill.weight d j.2.1*Twill.weight d j.2.2.1*Twill.weight d j.2.2.2

theorem charge_zero (hd : 0 < d) (h : Regular d B 6 A) (T : Input L I E) :
    (∑ j, burden d j*‖field A T j‖^2) ≤ 4^6*B*∑ y, ∑ i, ‖T y i‖^2 := by
  have he := weighted (N:=[]) hd (out_valid L) (by simp) h T
  change debit d (positive L) [] A T ≤ 4^6*B*price d [] T at he
  simpa only [debit,price,positive_eq,loss,List.map_nil,List.prod_nil,one_mul,mul_one,burden]
    using he

theorem charge_one (hd : 0 < d) (h : Regular d B 8 A) (T : Input L I E) (z : Site L) :
    (∑ j, burden d j*mask d (z-j.1)*‖field A T j‖^2) ≤
      4^8*B*∑ y, mask d (z-y)*∑ i, ‖T y i‖^2 := by
  have he := weighted hd (out_valid L) (in_valid z) h T
  change debit d (positive L) (negative z) A T ≤ 4^8*B*price d (negative z) T at he
  simpa only [debit,price,positive_eq,negative_eq,burden] using he

theorem charge_pair (hd : 0 < d) (h : Regular d B 10 A) (T : Input L I E) (z w : Site L) :
    (∑ j, burden d j*(mask d (z-j.1)*mask d (w-j.1))*‖field A T j‖^2) ≤
      4^10*B*∑ y, (mask d (z-y)*mask d (w-y))*∑ i, ‖T y i‖^2 := by
  have hn : ∀ u ∈ negative z ++ negative w, Ax u.1 := by
    intro u hu
    exact (List.mem_append.mp hu).elim (in_valid z _) (in_valid w _)
  have he := weighted hd (out_valid L) hn h T
  change debit d (positive L) _ A T ≤ 4^10*B*price d _ T at he
  simpa only [debit,price,positive_eq,negative_pair,burden] using he

theorem negative_three (d : ℝ) (z w v x : Site L) :
    loss d (negative z ++ negative w ++ negative v) x =
      mask d (z-x)*mask d (w-x)*mask d (v-x) := by
  rw [←negative_pair,←negative_eq]
  simp only [loss,List.map_append,List.prod_append]

theorem charge_three (hd : 0 < d) (h : Regular d B 12 A) (T : Input L I E) (z w v : Site L) :
    (∑ j, burden d j*(mask d (z-j.1)*mask d (w-j.1)*mask d (v-j.1))*‖field A T j‖^2) ≤
      4^12*B*∑ y, (mask d (z-y)*mask d (w-y)*mask d (v-y))*∑ i, ‖T y i‖^2 := by
  have hn : ∀ u ∈ negative z ++ negative w ++ negative v, Ax u.1 := by
    intro u hu
    exact (List.mem_append.mp hu).elim
      (fun h => (List.mem_append.mp h).elim (in_valid z _) (in_valid w _)) (in_valid v _)
  have he := weighted hd (out_valid L) hn h T
  change debit d (positive L) _ A T ≤ 4^12*B*price d _ T at he
  simpa only [debit,price,positive_eq,negative_three,burden] using he

end Verbena
end Moat
