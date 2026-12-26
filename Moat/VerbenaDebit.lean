module

public import Moat.VerbenaOrder

/-! # Weighted transport with three free momenta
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


variable {P : List (Skein.Index L)} {N : List (Site L × Site L)}

theorem gain_cost (d : ℝ) (h : Skein.Index L) (P : List (Skein.Index L)) (N : List (Site L × Site L))
    (A : Symbol L I) (T : Input L I E) :
    debit d (h::P) N A T ≤
      2*debit d P N A T + 2*debit d P N (delta d (0,h) A) T := by
  simp only [debit,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have he : gain d (h::P) j = ‖key (1/d) (boost h j)‖^2*gain d P j := by simp [gain]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (outer_estimate d h A T j)
    (mul_nonneg (gain_pos d P j) (loss_pos d N j.1))]

theorem loss_cost (hd : 0 < d) (v : Site L × Site L) (P : List (Skein.Index L)) (N : List (Site L × Site L))
    (A : Symbol L I) (T : Input L I E) :
    debit d P (v::N) A T ≤
      2*debit d P N A (Skein.strip d v T) +
      2*debit d P N (delta d (v.1,0,0,0) A) (Skein.strip d v T) := by
  simp only [debit,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have he : loss d (v::N) j.1 = (‖factor d v.1 (v.2-j.1)‖^2)⁻¹*loss d N j.1 := by
    simp [loss]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (inner_estimate hd v A T j)
    (mul_nonneg (gain_pos d P j) (loss_pos d N j.1))]

theorem output (hp : ∀ h ∈ P, Out h) (ha : Regular d B P.length A)
    (T : Input L I E) :
    debit d P [] A T ≤ 4^P.length*B*price d [] T := by
  induction P generalizing A with
  | nil =>
    rw [List.length_nil,Regular] at ha
    simpa only [debit,price,gain,loss,List.map_nil,List.prod_nil,List.length_nil,
      one_mul,pow_zero] using estimate ha T
  | cons h P ih =>
    rw [List.length_cons] at ha ⊢
    have hh : Step (0,h) := Or.inr ⟨rfl,hp _ (by simp)⟩
    have hP (v) (hv : v ∈ P) := hp v (List.mem_cons.mpr (.inr hv))
    refine (gain_cost d h P [] A T).trans ?_
    rw [pow_succ]
    linarith only [ih hP ha.down,ih hP (ha.diff hh)]

theorem weighted (hd : 0 < d) (hp : ∀ h ∈ P, Out h) (hn : ∀ v ∈ N, Ax v.1)
    (ha : Regular d B (P.length+N.length) A) (T : Input L I E) :
    debit d P N A T ≤ 4^(P.length+N.length)*B*price d N T := by
  induction N generalizing A T with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at ha ⊢
    exact output hp ha T
  | cons v N ih =>
    rw [List.length_cons,←Nat.add_assoc] at ha ⊢
    have hv : Step (v.1,0,0,0) := Or.inl ⟨hn _ (by simp),rfl⟩
    have hN (u) (hu : u ∈ N) := hn u (List.mem_cons.mpr (.inr hu))
    refine (loss_cost hd v P N A T).trans ?_
    rw [pow_succ,←shift_price]
    linarith only [ih hN ha.down (Skein.strip d v T),ih hN (ha.diff hv) (Skein.strip d v T)]

end Verbena
end Moat
