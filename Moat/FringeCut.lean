module

public import Moat.FringeRatio

/-! # Splitting off the endpoints of the high radial window
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fringe
open Moat.Chords Moat.Mirror Moat.Spectral
variable {L N : ℕ} [NeZero L] {k q p : Site L} {Z S R : Finset (Site L)}
    {x z α t u a b r d A M C : ℝ} {ψ : Wave (Site L)} {f g : Site L → ℝ}

variable {K : Square L} {β ε δ ρ : ℝ}


open Moat.Belt

def center (N : ℕ) (ε δ β : ℝ) (k : Site L) :=
  if height k < β/2 then 1-total N ε δ β k else 0

def outer (N : ℕ) (ε δ β : ℝ) (k : Site L) :=
  if height k < β/2 then 0 else 1-total N ε δ β k

theorem cut_eq (N : ℕ) (ε δ β : ℝ) (k : Site L) :
    center N ε δ β k + total N ε δ β k + outer N ε δ β k = 1 := by
  unfold center outer
  split <;> ring

theorem cut_bounds (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (N : ℕ) (β : ℝ) (k : Site L) :
    (0 ≤ center N ε δ β k ∧ center N ε δ β k ≤ 1) ∧
    (0 ≤ outer N ε δ β k ∧ outer N ε δ β k ≤ 1) := by
  have h := limited hd hd' N ε β k
  have h' : 0 ≤ total N ε δ β k := sum_nonneg fun i _ => nonneg he hd β i k
  unfold center outer
  split <;> constructor <;> constructor <;> linarith only [h,h']

theorem inside (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (hβ : β ≤ 1) (hδ : 8*δ ≤ β) (hN : 1 ≤ Belt.pay ε δ N)
    (hk : center N ε δ β k ≠ 0) : height k ≤ 3*Belt.pay ε δ 0 := by
  rw [center] at hk
  split at hk
  · rename_i h
    by_contra! heq
    exact hk (sub_eq_zero.mpr (full hd hd' hβ hN
      (by linarith only [heq,pay_lower he hd 0,
        mul_le_of_le_one_left (positive he hd 0).le he',hd])
      (by linarith only [hδ,h])).symm)
  exact (hk rfl).elim

omit [NeZero L] in
theorem below (k : Site L) : height k ≤ 3 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [height,sq_abs]
  exact (g_sq_le_nine _).trans_eq (by norm_num)

theorem high (h : estimate ψ a C K) (hC : 0 ≤ C) (ha : a ≤ 3)
    (hβ : 0 < β) (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1)
    (hu : ∀ k, f k ≠ 0 → β/2 ≤ height k)
    (hg : ∀ q, 0 ≤ g q ∧ g q ≤ 1) :
    bill K (rank f g) ^ 2 ≤ 36*C/β^2 * kinetic ψ := by
  have hh : (β/2)^2 * fee ψ f ≤ kinetic ψ := by
    simpa only [Fintype.sum_unique] using
      charge (m:=fun _ : Unit => f) (c:=fun _ => β/2) (fun _ k => (hf k).1)
        (fun k => by rw [Fintype.sum_unique];exact (hf k).2) (fun _ => by positivity)
        (fun _ => hu) ψ
  refine (h 3 3 ha le_rfl _ _ hf hg (fun k _ => below k) (fun q _ => below q)).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh hC]

end Fringe
end Moat
