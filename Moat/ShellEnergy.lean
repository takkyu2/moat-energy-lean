module

public import Moat.SideOsc
public import Moat.SideSeries

/-! # Summing the energy of disjoint radial annuli only once
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spectral
open Moat.Dual

variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]

variable {h t a b : ℝ} {S T : Finset (Site L)} {N : ℕ} {ψ : Wave (Site L)}
    {K : Square L} {rep : Repulsion}

def kineticOn (ψ : Wave (Site L)) (S : Finset (Site L)) :=
  ∑ k ∈ S, g (momentum k)^2 * ‖mode k ψ‖^2

theorem kineticOn_pos (ψ : Wave (Site L)) (S : Finset (Site L)) : 0 ≤ kineticOn ψ S :=
  sum_nonneg fun _ _ => by positivity

theorem kineticOn_le (ψ : Wave (Site L)) (S : Finset (Site L)) : kineticOn ψ S ≤ kinetic ψ := by
  rw [kinetic_eq]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => by positivity

theorem local_tail (ψ : Wave (Site L)) (ht : 0 < t) (h : ∀ k ∈ S, k ∉ shell L t) :
    occ ψ S ≤ kineticOn ψ S / t^2 := by
  rw [le_div_iff₀ (by positivity),occ,sum_mul]
  refine sum_le_sum fun k hk => ?_
  rw [mul_comm]
  have hh : t < |g (momentum k)| := not_le.mp fun he => h k hk (mem_shell.mpr he)
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ ht.le hh.le 2).trans_eq (sq_abs _))
    (sq_nonneg _)

def outside (L : ℕ) [NeZero L] (t : ℝ) := shell L (4*t) \ shell L t

def slice (ψ : Wave (Site L)) (h : ℝ) (j : ℕ) := kineticOn ψ (outside L (4^j*h))

theorem slice_pos (ψ : Wave (Site L)) (h : ℝ) (i : ℕ) : 0 ≤ slice ψ h i :=
  kineticOn_pos ..

theorem slice_telescope (hh : 0 < h) (ψ : Wave (Site L)) (j : ℕ) :
    (∑ i ∈ range j, slice ψ h i) + kineticOn ψ (shell L h) =
      kineticOn ψ (shell L (4^j*h)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,add_right_comm,ih,pow_succ',mul_assoc,add_comm]
    have ht : 0 < 4^j*h := by positivity
    exact sum_sdiff (shell_mono L (by linarith : 4^j*h ≤ 4*(4^j*h)))

theorem slice_sum (hh : 0 < h) (ψ : Wave (Site L)) (j : ℕ) :
    ∑ i ∈ range j, √(slice ψ h i) ≤ √(j:ℝ)*√(kinetic ψ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (kinetic_nonneg _)]
  have he := sum_mul_sq_le_sq_mul_sq (range j) (fun _ => (1:ℝ)) (fun i => √(slice ψ h i))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_range,sq_sqrt (slice_pos ..)] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (kineticOn_pos ..)).trans
      ((slice_telescope hh ψ j).trans_le (kineticOn_le ..))) (Nat.cast_nonneg _))

theorem local_step (hc : Side.Charged K ψ (shell L (4*t)) a)
    (hk : Symmetric K) (ha : 0 ≤ a) (ht : 0 < t) :
    |level K (4*t) - level K t| ≤ 2*a*(√(kineticOn ψ (outside L t))/t) := by
  have hs := shell_mono L (by linarith : t ≤ 4*t)
  have hu : outside L t ⊆ shell L (4*t) := sdiff_subset
  have he := sqrt_le_sqrt (local_tail ψ ht (S:=outside L t) (fun _ h => (mem_sdiff.mp h).2))
  rw [sqrt_div (kineticOn_pos ..),sqrt_sq ht.le] at he
  rw [level,level,rect_diff K hs,hk.transpose (shell L t)]
  refine (abs_add_le ..).trans ((add_le_add (hc _ _ hu (subset_refl _)) (hc _ _ hu hs)).trans ?_)
  rw [←two_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end Spectral
end Moat
