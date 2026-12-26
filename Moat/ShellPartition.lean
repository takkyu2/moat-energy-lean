module

public import Moat.ShellRange

/-! # Equal logarithmic windows, tapered from both ends
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LogShell

variable {N : ℕ} {P H w x y a b d : ℝ}

def depth (i : Fin N) : ℝ := min N (min ((2:ℝ)^i.val) (2^i.rev.val))

def ratio (x : ℝ) := x/(x+1)

def start (P H w : ℝ) (i : Fin N) := H*w*P^i.val
def lower (P H w : ℝ) (i : Fin N) := start P H w i / ratio (depth i)
def upper (P H w : ℝ) (i : Fin N) := P * start P H w i

theorem depth_one (i : Fin N) : 1 ≤ depth i := by
  have hn : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt i.isLt)
  exact le_min (by exact_mod_cast hn) (le_min (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (by norm_num)))

theorem depth_pos (i : Fin N) : 0 < depth i := zero_lt_one.trans_le (depth_one i)

theorem depth_cap (i : Fin N) : depth i ≤ N := min_le_left ..

theorem ratio_ge (hx : 1 ≤ x) : 1/2 ≤ ratio x := by
  rw [ratio, le_div_iff₀ (by linarith : 0 < x+1)]
  linarith

theorem ratio_pos (hx : 1 ≤ x) : 0 < ratio x := by linarith [ratio_ge hx]

theorem ratio_lt (hx : 1 ≤ x) : ratio x < 1 := by
  rw [ratio,div_lt_one (by linarith : 0 < x+1)]
  linarith

theorem geom (N : ℕ) : ∑ i : Fin N, (1/(2:ℝ)^i.val) ≤ 2 := by
  simp_rw [one_div,← inv_pow]
  rw [Fin.sum_univ_eq_sum_range (fun i => (2:ℝ)⁻¹^i)]
  linarith only [geom_sum_mul (2:ℝ)⁻¹ N,pow_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹) N]

theorem summable (N : ℕ) : ∑ i : Fin N, (1/depth i) ≤ 5 := by
  have he (i : Fin N) : 1/depth i ≤ 1/(N:ℝ) + 1/2^i.val + 1/2^i.rev.val := by
    unfold depth
    simp only [min_def]
    split_ifs <;> linarith only [show (0:ℝ) ≤ 1/N by positivity,
      show (0:ℝ) ≤ 1/2^i.val by positivity,show (0:ℝ) ≤ 1/2^i.rev.val by positivity]
  have hf : ∑ i : Fin N, (1/(2:ℝ)^i.rev.val) ≤ 2 :=
    (Equiv.sum_comp (Fin.revPerm (n := N)) (fun i => 1/(2:ℝ)^i.val)).le.trans (geom N)
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have : (N:ℝ)*(1/N) ≤ 1 := by
    by_cases hn : N = 0
    · simp [hn]
    rw [one_div,mul_inv_cancel₀ (by exact_mod_cast hn : (N:ℝ) ≠ 0)]
  linarith only [geom N,hf,this]

theorem edge (hP : 2^40 ≤ P) (i : Fin N) :
    depth i ^ 40 ≤ P^i.val ∧ depth i ^ 40 ≤ P^i.rev.val := by
  have h₁ : depth i ≤ 2^i.val := (min_le_right ..).trans (min_le_left ..)
  have h₂ : depth i ≤ 2^i.rev.val := (min_le_right ..).trans (min_le_right ..)
  have he (j : ℕ) (h : depth i ≤ 2^j) : depth i ^ 40 ≤ P^j := by
    refine (pow_le_pow_left₀ (depth_pos i).le h 40).trans ?_
    rw [← pow_mul,mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hP j
  exact ⟨he _ h₁,he _ h₂⟩

theorem before (hP : 1 ≤ P) (hH : 0 < H) (hw : 0 < w) {i j : Fin N}
    (h : i < j) : upper P H w i < lower P H w j := by
  have hp := zero_lt_one.trans_le hP
  have he : 0 < start P H w j := by unfold start;positivity
  refine lt_of_le_of_lt ?_ ((lt_div_iff₀ (ratio_pos (depth_one j))).mpr
    (mul_lt_of_lt_one_right he (ratio_lt (depth_one j))))
  rw [upper,start,start,mul_left_comm,←pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP (show i.val+1 ≤ j.val from h))
    (by positivity)

end LogShell
end Moat
