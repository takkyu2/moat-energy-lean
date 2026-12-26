module

public import Moat.ChiveTint
public import Moat.VerbenaDispersion
public import Moat.VerbenaDebit

/-! # Momentum fiber estimates for three relative variables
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

open Moat.Atlas

abbrev Wide (d B : ℝ) (n : ℕ) (A : Symbol L I) := Chive.Control Step d B n A

theorem Regular.wide (h : Regular d B n A) : Wide d B n A := by
  induction n generalizing A with
  | zero =>
    rw [Wide,Chive.Control]
    intro k
    apply Chive.trace
    exact h.toQuota k
  | succ n ih =>
    rw [Wide,Chive.Control]
    exact ⟨ih h.down,fun _ hv => ih (h.diff hv)⟩

theorem wide_dispersion (h : Wide d B n A) (hd : 0 < d) (hl : step L ≤ d)
    {ρ : Index L → Site L} (hp : Path ρ) :
    Wide d (34*(4^n*B)) n (Verbena.dispersive ρ A) := by
  let f := fun w => phase (ρ w) (ex L)
  let l := fun w => phase (ρ w) (ey L)
  have h₁ := Chive.regular_axis h (f:=f) (path_step hd hl hp (Or.inl rfl))
  have h₂ := Chive.regular_axis h (f:=l) (path_step hd hl hp (Or.inr rfl))
  have ha := (h₁.add h₂).scale (c:=1/2) (by norm_num)
  have hb := ha.add (h.scale (c:=-1) (by simp))
  have he : Verbena.dispersive ρ A =
      fun w i => (1/2:ℂ)*((f w+conj (f w))*A w i+(l w+conj (l w))*A w i)+
        -1*A w i := by
    funext w i
    simp only [Verbena.dispersive,Verbena.tint,←phase_symbol,f,l]
    ring
  rw [he]
  have hu := le_mul_of_one_le_left h.nonneg (one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 4))
  exact hb.mono (by linarith only [hu])


theorem wide_estimate (h : Wide d B 0 A) (T : Input L I E) :
    (∑ j, ‖field A T j‖^2) ≤ B * ∑ u, ∑ i, ‖T u i‖^2 := by
  have he : (∑ k, ∑ i, ‖fourier (fun u => T u i) k‖^2) = ∑ u, ∑ i, ‖T u i‖^2 := by
    rw [sum_comm]
    simp_rw [parseval]
    rw [sum_comm]
  rw [field,isometry,←he,mul_sum,Fintype.sum_prod_type (α₁:=Site L)]
  exact sum_le_sum fun k _ => (h.bound k).2 E (fun i => fourier (fun u => T u i) k)

theorem wide_output (hp : ∀ h ∈ P, Out h) (ha : Wide d B P.length A)
    (T : Input L I E) :
    debit d P [] A T ≤ 4^P.length*B*price d [] T := by
  induction P generalizing A with
  | nil =>
    rw [List.length_nil] at ha
    simpa only [debit,price,gain,loss,List.map_nil,List.prod_nil,List.length_nil,
      one_mul,pow_zero] using wide_estimate ha T
  | cons h P ih =>
    rw [List.length_cons] at ha ⊢
    have hh : Step (0,h) := Or.inr ⟨rfl,hp _ (by simp)⟩
    have hP (v) (hv : v ∈ P) := hp v (List.mem_cons.mpr (.inr hv))
    refine (gain_cost d h P [] A T).trans ?_
    rw [pow_succ]
    linarith only [ih hP ha.down,ih (A:=delta d (0,h) A) hP (ha.diff hh)]

theorem wide_weighted (hd : 0 < d) (hp : ∀ h ∈ P, Out h) (hn : ∀ v ∈ N, Ax v.1)
    (ha : Wide d B (P.length+N.length) A) (T : Input L I E) :
    debit d P N A T ≤ 4^(P.length+N.length)*B*price d N T := by
  induction N generalizing A T with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at ha ⊢
    exact wide_output hp ha T
  | cons v N ih =>
    rw [List.length_cons,←Nat.add_assoc] at ha ⊢
    have hv : Step (v.1,0,0,0) := Or.inl ⟨hn _ (by simp),rfl⟩
    have hN (u) (hu : u ∈ N) := hn u (List.mem_cons.mpr (.inr hu))
    refine (loss_cost hd v P N A T).trans ?_
    rw [pow_succ,←shift_price]
    linarith only [ih hN ha.down (Skein.strip d v T),ih (A:=delta d (v.1,0,0,0) A) hN (ha.diff hv) (Skein.strip d v T)]

end Verbena
end Moat
