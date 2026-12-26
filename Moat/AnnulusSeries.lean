module

public import Moat.ShellEnergy

/-! # Cauchy summation of the commutator and geometric summation of the normal term
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spectral
open Moat.Dual

variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]

variable {h t a b : ℝ} {N : ℕ} {ψ : Wave (Site L)}
    {K : Square L} {rep : Repulsion}

def rate (a b t : ℝ) (i : ℕ) := a*t + b*(i+1:ℝ)*√t

def delta (ψ : Wave (Site L)) (a b h : ℝ) (j : ℕ) :=
  8*a*√(slice ψ h j) + 8*b*√(kinetic ψ)*((j+1:ℝ)/√(4^j*h))

def seriesCost (ψ : Wave (Site L)) (N j : ℕ) (a b h : ℝ) :=
  (a*h+b*√h)*√N + 8*a*(√j*√(kinetic ψ)) + 8*b*√(kinetic ψ)*(4/√h)

theorem delta_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h)
    (hk : Symmetric K) (j : ℕ)
    (hc : Side.Charged K ψ (shell L (4^(j+1)*h)) (rate a b (4^(j+1)*h) (j+1))) :
    |level K (4^(j+1)*h) - level K (4^j*h)| ≤ delta ψ a b h j := by
  have ht : 0 < 4^j*h := by positivity
  rw [pow_succ',mul_assoc] at hc ⊢
  refine (local_step hc hk (by unfold rate;positivity) ht).trans ?_
  have hs := sqrt_pos.mpr ht
  have he : √(slice ψ h j) ≤ √(kinetic ψ) := sqrt_le_sqrt (kineticOn_le ..)
  rw [rate,Side.sqrt_next ht,delta,←show slice ψ h j = kineticOn ψ (outside L (4^j*h)) from rfl,
    mul_add (2:ℝ),add_mul]
  refine add_le_add (le_of_eq (by field_simp;ring)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right he ht.le) (by positivity)) ?_
  push_cast
  have hi : (j:ℝ)+1+1 ≤ 2*(j+1:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hpos := kinetic_nonneg ψ
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hb) (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)) ?_
  exact le_of_eq (by field_simp;rw [sq_sqrt ht.le];ring)

theorem sum_delta (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h)
    (ψ : Wave (Site L)) (j : ℕ) :
    ∑ i ∈ range j, delta ψ a b h i ≤
      8*a*(√j*√(kinetic ψ)) + 8*b*√(kinetic ψ)*(4/√h) := by
  simp only [delta,sum_add_distrib,←mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (slice_sum hh ψ j) (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ j)) (fun i _ _ => by positivity)).trans
    (Side.indexSeries hh j)

theorem sum_charges (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h)
    (hψ : State rep N ψ) (hk : Symmetric K)
    (hc : ∀ i, Side.Charged K ψ (shell L (4^i*h)) (rate a b (4^i*h) i))
    (j : ℕ) : |level K (4^j*h)| ≤ seriesCost ψ N j a b h := by
  have he : |level K (4^j*h)| ≤ (a*h+b*√h)*√N + ∑ i ∈ range j, delta ψ a b h i := by
    induction j with
    | zero =>
      simp only [pow_zero,one_mul,range_zero,sum_empty,add_zero]
      have hh' := hc 0
      simp only [pow_zero,one_mul,rate,Nat.cast_zero,zero_add,mul_one] at hh'
      exact (hh' _ _ (subset_refl _) (subset_refl _)).trans (mul_le_mul_of_nonneg_left
        (sqrt_le_sqrt (occ_le hψ _)) (by positivity))
    | succ j ih =>
      rw [sum_range_succ,←add_assoc]
      exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub ..).trans
        (delta_le ha hb hh hk j (hc _))) |>.trans (add_le_add ih le_rfl)
  rw [seriesCost,add_assoc]
  exact he.trans (add_le_add le_rfl (sum_delta ha hb hh ψ j))

end Spectral
end Moat
