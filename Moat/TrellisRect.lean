module

public import Moat.PatchTrim
public import Moat.VaneTips

/-! # Weighted rectangles with a narrow second leg
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Trellis
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {F : Site L → Site L → J → ℝ} {i : J}
open Moat.Track
variable {H : ℕ} {Z S R : Finset (Site L)}
open Moat.Spectral Moat.Dual Moat.Localized
variable {Y : Finset (Site L)} {U : Site L → J → ℝ}
    {W : Site L → Site L → J → ℝ} {a b D : ℝ}
variable {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)}
    {M : Family L Unit J} {h E G : ℝ}
open Moat.Cloud
variable {X Y' : VectorMask L Unit J} {u τ T K ρ : ℝ} {j m n : ℕ}


open Moat.Patchwork

variable {P : Square L} {f g ξ φ : Site L → ℝ}
open Moat.Across

def Narrow (P : Square L) (ψ : Wave (Site L)) (t b A : ℝ) :=
  ∀ S R, S ⊆ shell L t → R ⊆ shell L b → |rect P S R| ≤ A*√(occ ψ S)

def masked (P : Square L) (f g : Site L → ℝ) : Square L :=
  fun k q => rank f g k q * P k q

theorem narrow_rect (h : Narrow P ψ t b G) (hg : 0 ≤ G)
    (hf : UnitMask f) (hw : UnitMask g)
    (hq : ∀ q, g q ≠ 0 → height q ≤ b) (hS : S ⊆ shell L t) :
    |rect (masked P f g) S univ| ≤ G*√(occ ψ S) := by
  have hu (k : Site L) : 0 ≤ cut S f k ∧ cut S f k ≤ 1 := by
    rw [cut]
    split
    · exact hf k
    exact ⟨le_rfl,zero_le_one⟩
  have ha : Fringe.fee ψ (cut S f) ≤ occ ψ S := by
    rw [Fringe.fee,occ]
    simp only [cut,ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter]
    exact sum_le_sum fun k _ => mul_le_of_le_one_left (sq_nonneg _) (hf k).2
  have ho := occ_nonneg ψ S
  apply le_of_sq_le_sq _ (by positivity)
  have he : cut univ g = g := by funext k; simp [cut]
  unfold masked
  rw [sq_abs,rect_bill,he,mul_pow,sq_sqrt ho,mul_comm]
  refine le_trans (Fringe.fractional (C:=G^2) hu hw ?_)
    (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  intro U Y hs hr
  have hi : U ⊆ S := fun k hk => by_contra fun hn => hs k hk (by simp [cut,hn])
  have hj : Y ⊆ shell L b := fun q hy => mem_shell.mpr (hq q (hr q hy))
  have hu₀ := pow_le_pow_left₀ (abs_nonneg _) (h U Y (hi.trans hS) hj) 2
  rwa [sq_abs,mul_pow,sq_sqrt (occ_nonneg ..),mul_comm (G^2)] at hu₀

theorem step (h : Narrow P ψ (4*t) b G) (hg : 0 ≤ G)
    (hf : UnitMask f) (hw : UnitMask g)
    (hq : ∀ q, g q ≠ 0 → height q ≤ b) (ht : 0 < t) :
    |rect (masked P f g) (shell L (4*t)) univ - rect (masked P f g) (shell L t) univ| ≤
      G*(√(kineticOn ψ (outside L t))/t) := by
  have hs := shell_mono L (by linarith : t ≤ 4*t)
  have hu : outside L t ⊆ shell L (4*t) := sdiff_subset
  have he := sqrt_le_sqrt (local_tail ψ ht (S:=outside L t) (fun _ h => (mem_sdiff.mp h).2))
  rw [sqrt_div (kineticOn_pos ..),sqrt_sq ht.le] at he
  rw [show rect (masked P f g) (shell L (4*t)) univ - rect (masked P f g) (shell L t) univ =
      rect (masked P f g) (outside L t) univ from (sub_eq_iff_eq_add.mpr (sum_sdiff hs).symm)]
  exact (narrow_rect h hg hf hw hq hu).trans (mul_le_mul_of_nonneg_left he hg)

theorem outer_sum (ha : 0 < a) (hG : 0 ≤ G)
    (hf : UnitMask f) (hw : UnitMask g)
    (hx : ∀ k, height k ≤ a → f k = 0)
    (hq : ∀ q, g q ≠ 0 → height q ≤ b)
    (hc : ∀ t, a ≤ t → Narrow P ψ t b (G*t)) (hm : 3 ≤ 4^m*a) :
    |bill P (rank f g)| ≤ 4*G*(√m*√(kinetic ψ)) := by
  have h₁ (j : ℕ) :
      |rect (masked P f g) (shell L (4^j*a)) univ| ≤ 4*G*∑ i ∈ range j, √(Spectral.slice ψ a i) := by
    induction j with
    | zero =>
      rw [pow_zero,one_mul,range_zero,sum_empty,mul_zero,rect,sum_eq_zero,abs_zero]
      exact fun k hk => sum_eq_zero fun q _ => by simp [masked,rank,hx k (mem_shell.mp hk)]
    | succ j ih =>
      have ht : 0 < 4^j*a := by positivity
      have hj : a ≤ 4^j*a := le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num))
      have he := step (hc (4*(4^j*a)) (by linarith only [hj,ha])) (by positivity) hf hw hq ht
      rw [sum_range_succ,mul_add,pow_succ',mul_assoc]
      have hf₁ := (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans he))
      refine hf₁.trans ?_
      rw [add_comm (4*G*_)]
      refine add_le_add (le_of_eq ?_) ih
      rw [Spectral.slice]
      field_simp
  have he := h₁ m
  rw [shell_full L hm] at he
  exact he.trans (mul_le_mul_of_nonneg_left (slice_sum ha ψ m) (by positivity))

end Trellis
end Moat
