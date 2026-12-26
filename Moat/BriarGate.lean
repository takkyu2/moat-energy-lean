module

public import Moat.BriarRadial

/-! # Resolvent mass for a small total momentum and optional tip restriction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Briar
open Moat.Chords Moat.Skein Moat.Tray Moat.Atlas
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J] {n : ℕ}
    {σ t d w R e B C D α u θ : ℝ}
    {k p q : Site L} {x y : Index L}
    {S : Finset (Site L)}
local notation "𝑽" => volume L


def gate (R : ℝ) (S : Finset (Site L)) (k p : Site L) : Prop :=
  k+p ∈ Aperture.disk L R ∧ (k ∈ S ∨ p ∈ S)

def tax (σ R : ℝ) (S : Finset (Site L)) (k p q : Site L) :=
  if gate R S k p then PairLog.propagator σ k p q else 0

def cost (σ R : ℝ) (S : Finset (Site L)) (k p : Site L) :=
  if k+p ∈ Aperture.disk L R then (if k ∈ S then radial σ k else 0) else 0

theorem point (hσ : 0 < σ) (R : ℝ) (S : Finset (Site L)) (k p q : Site L) :
    tax σ R S k p q ≤ cost σ R S k p + cost σ R S p k := by
  have hn (k p : Site L) : 0 ≤ cost σ R S k p := by
    unfold cost
    split_ifs <;> first | exact (radial_pos hσ k).le | exact le_rfl
  unfold tax
  split
  next h =>
    have hk := h.1
    rcases h.2 with h|h
    · refine le_add_of_le_of_nonneg ?_ (hn _ _)
      rw [cost,ite_eq_left hk,ite_eq_left h]
      exact inv_anti₀ ((sq_pos_of_pos hσ).trans_le (le_max_left _ _))
        (max_le_max le_rfl (by unfold PairLog.sumSq; linarith only [sq_nonneg (height p),sq_nonneg (height q)]))
    · refine le_add_of_nonneg_of_le (hn _ _) ?_
      rw [cost,add_comm p k,ite_eq_left hk,ite_eq_left h]
      exact inv_anti₀ ((sq_pos_of_pos hσ).trans_le (le_max_left _ _))
        (max_le_max le_rfl (by unfold PairLog.sumSq; linarith only [sq_nonneg (height k),sq_nonneg (height q)]))
  exact add_nonneg (hn _ _) (hn _ _)

theorem aggregate (σ R : ℝ) (S : Finset (Site L)) :
    ∑ k, ∑ p, cost σ R S k p =
      ((Aperture.disk L R).card:ℝ)*∑ k ∈ S, radial σ k := by
  have h (k : Site L) :
      ∑ p, cost σ R S k p = ((Aperture.disk L R).card:ℝ)*
        (if k ∈ S then radial σ k else 0) := by
    rw [show (∑ p, cost σ R S k p) =
      ∑ P, if P ∈ Aperture.disk L R then (if k ∈ S then radial σ k else 0) else 0 from
        Equiv.sum_comp (Equiv.addLeft k)
          (fun P => if P ∈ Aperture.disk L R then (if k ∈ S then radial σ k else 0) else 0)]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  simp_rw [h]
  rw [← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter]

theorem quota (hσ : 0 < σ) (hR : 0 < R) (hu : R ≤ 1/2) (hl : 1 ≤ R*L)
    (he : (∑ k ∈ S, radial σ k) ≤ e*𝑽/σ) (z : Site L) :
    ∑ p, ∑ q, tax σ R S (z-(p+q)) p q ≤ 72*R^2*e/σ*𝑽^2 := by
  rw [← Tray.cycle]
  refine (sum_le_sum fun k _ => sum_le_sum fun p _ => point hσ R S k p _).trans ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f:=fun k p => cost σ R S p k),aggregate]
  have hx := mul_le_mul (Aperture.disk_card hR hu hl) he
    (sum_nonneg fun k _ => (radial_pos hσ k).le) (by have hv := volume_pos L; positivity)
  exact (add_le_add hx hx).trans_eq (by ring)

end Briar
end Moat
