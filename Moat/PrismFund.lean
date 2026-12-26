module

public import Moat.GlideFixed

/-! # Local weights containing occupation and kinetic energy
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Prism
open Moat.SpanPair
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}

open Moat.Opposite
variable {k' l' : Site L} {τ w a b : ℝ}


open Moat.Pane
variable {Q : Site L}

open Moat.Dual Moat.Localized
variable {S R X : Finset (Site L)} {N j : ℕ} {ψ : Wave (Site L)}
  {M : Family L Unit (Site L)} {rep : Repulsion}
  {W : Site L → Site L → Site L → ℝ} {U : Site L → Site L → ℝ}
open Moat.Glide
variable {h : ℝ} {n m : ℕ} {D : Finset (Site L)}


def fund (ψ : Wave (Site L)) (h : ℝ) (S : Finset (Site L)) :=
  Lens.amount ψ S (tax h)

theorem fund_pos (ψ : Wave (Site L)) (h : ℝ) (S : Finset (Site L)) :
    0 ≤ fund ψ h S :=
  sum_nonneg fun _ _ => mul_nonneg (tax_nonneg ..) (sq_nonneg _)

theorem fund_mono (ψ : Wave (Site L)) (h : ℝ) (hs : S ⊆ R) :
    fund ψ h S ≤ fund ψ h R :=
  sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => mul_nonneg (tax_nonneg ..) (sq_nonneg _)

theorem fund_lower (ψ : Wave (Site L)) (h : ℝ) (S : Finset (Site L)) :
    occ ψ S ≤ fund ψ h S := by
  refine sum_le_sum fun k _ => le_mul_of_one_le_left (sq_nonneg _) ?_
  rw [tax]
  linarith only [show 0 ≤ height k^2/h^2 by positivity]

theorem fund_height (ψ : Wave (Site L)) (hh : 0 < h) (ha : h ≤ a) (S : Finset (Site L)) :
    Lens.amount ψ S (tax a) ≤ fund ψ h S := by
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [tax,tax]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_left
    (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hh.le ha 2))) (by norm_num)

theorem fund_upper (hψ : State rep N ψ) (hh : 0 < h) (he : kinetic ψ ≤ h^2*N)
    (S : Finset (Site L)) : fund ψ h S ≤ 16*N := by
  refine (Track.charge ψ S h).trans ?_
  have hs := occ_mono ψ (subset_univ S)
  unfold occ at hs
  rw [mode_mass hψ] at hs
  have hv : kinetic ψ/h^2 ≤ N := (div_le_iff₀ (by positivity)).mpr
    (he.trans_eq (mul_comm _ _))
  unfold occ
  linarith only [hv,hs]

theorem fund_tail (ψ : Wave (Site L)) (hh : 0 < h) (ht : 0 < t)
    (hs : ∀ k ∈ S, k ∉ shell L t) :
    t^2*occ ψ S ≤ h^2*fund ψ h S := by
  rw [occ,fund,Lens.amount,mul_sum,mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hk' : t ≤ height k := (not_le.mp fun hn => hs k hk (mem_shell.mpr hn)).le
  refine (pow_le_pow_left₀ ht.le hk' 2).trans ?_
  rw [tax]
  field_simp
  linarith only [sq_nonneg (height k),sq_nonneg h]

theorem budget (ψ : Wave (Site L)) (h : ℝ) (S : Finset (Site L)) :
    √(occ ψ S) ≤ √(fund ψ h S) := sqrt_le_sqrt (fund_lower ..)

theorem budget_mono (ψ : Wave (Site L)) (h : ℝ) (hs : S ⊆ R) :
    √(fund ψ h S) ≤ √(fund ψ h R) := sqrt_le_sqrt (fund_mono _ _ hs)

theorem tail (ψ : Wave (Site L)) (hh : 0 < h) (ht : 0 < t)
    (hs : ∀ k ∈ S, k ∉ shell L t) : t*√(occ ψ S) ≤ h*√(fund ψ h S) := by
  have he := sqrt_le_sqrt (fund_tail ψ hh ht hs)
  rwa [sqrt_mul (sq_nonneg _),sqrt_sq ht.le,sqrt_mul (sq_nonneg _),sqrt_sq hh.le] at he

end Prism
end Moat
