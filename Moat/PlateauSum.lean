module

public import Moat.Plateau

/-! # Exact low momentum filter split with a near-unit frame bound
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Plateau
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}

theorem layers (Z W Y : Finset (Site L)) (j : ℕ) (k l : Site L) :
    (∑ i, soften Z (Cloud.base W) j (k-i)*Cloud.base Y (l+i)) / W.card =
      soften Z (Cloud.avg W (Cloud.base Y)) j (k+l) := by
  induction j generalizing k with
  | zero => exact Screen.one_layer W _ k l
  | succ j ih =>
    change (∑ i, Cloud.avg Z (soften Z (Cloud.base W) j) (k-i)*Cloud.base Y (l+i)) / W.card =
      Cloud.avg Z (soften Z (Cloud.avg W (Cloud.base Y)) j) (k+l)
    simp only [Cloud.avg,div_mul_eq_mul_div,sum_mul]
    rw [←sum_div,sum_comm,div_right_comm,sum_div _ _ (W.card:ℝ)]
    simp_rw [sub_right_comm k _ _,ih]
    congr 1
    exact sum_congr rfl fun z _ => by rw [sub_add_eq_add_sub]

def gate (Z Y W : Finset (Site L)) :=
  soften Z (Cloud.avg Y (Cloud.base W)) 4

def front (Z Y : Finset (Site L)) (i k : Site L) : ℝ :=
  soften Z (Cloud.base Y) 4 (k-i) / √(Y.card:ℝ)

def back (Y W : Finset (Site L)) (i k : Site L) : ℝ :=
  Cloud.base W (k+i) / √(Y.card:ℝ)

theorem split_exact (Z Y W : Finset (Site L)) (k l : Site L) :
    gate Z Y W (k+l) = ∑ i, front Z Y i k * back Y W i l := by
  unfold gate
  rw [←layers Z Y W]
  simp only [front,back,div_mul_div_comm,Real.mul_self_sqrt (Nat.cast_nonneg _),sum_div]

theorem soft_total (hz : 0 < (Z.card:ℝ)) (j : ℕ) :
    ∑ k, soften Z (Cloud.base Y) j k = (Y.card:ℝ) := by
  induction j with
  | zero => exact Screen.base_total Y
  | succ j ih =>
    simp only [soften,Cloud.avg,←sum_div]
    rw [sum_comm]
    have hh (z : Site L) : ∑ k, soften Z (Cloud.base Y) j (k-z) = (Y.card:ℝ) :=
      ((Equiv.subRight z).sum_comp (soften Z (Cloud.base Y) j)).trans ih
    simp_rw [hh]
    rw [sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ hz.ne']

theorem soft_norm (hz : 0 < (Z.card:ℝ)) (j : ℕ) :
    ∑ k, (soften Z (Cloud.base Y) j k)^2 ≤ (Y.card:ℝ) :=
  (sum_le_sum (s:=univ) fun k _ => Screen.unit_sq (soften_unit Z (base_unit Y) j k).1
    (soften_unit Z (base_unit Y) j k).2).trans_eq (soft_total hz j)

theorem front_sq (hz : 0 < (Z.card:ℝ)) (hy : 0 < (Y.card:ℝ)) (k : Site L) :
    ∑ i, (front Z Y i k)^2 ≤ 1 := by
  simp only [front,div_pow,sq_sqrt (Nat.cast_nonneg _),←sum_div]
  rw [div_le_iff₀ hy,one_mul]
  exact le_trans (le_of_eq ((Equiv.subLeft k).sum_comp (fun u => (soften Z (Cloud.base Y) 4 u)^2)))
    (soft_norm hz 4)

theorem back_sq (hy : 0 < (Y.card:ℝ)) (hc : (W.card:ℝ) ≤ (1+ε)*Y.card) (k : Site L) :
    ∑ i, (back Y W i k)^2 ≤ 1+ε := by
  simp only [back,div_pow,sq_sqrt (Nat.cast_nonneg _),←sum_div]
  rw [div_le_iff₀ hy]
  refine le_trans (le_of_eq (Equiv.sum_comp (Equiv.addLeft k) (fun u => (Cloud.base W u)^2))) ?_
  exact (sum_le_sum fun i _ => Screen.unit_sq (base_unit W i).1
    (base_unit W i).2).trans ((Screen.base_total _).trans_le hc)

end Plateau
end Moat
