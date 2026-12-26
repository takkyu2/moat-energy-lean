module

public import Moat.OrbitBins

/-! # An upper bound with the sharp factor two for the high commutator
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Orbit
open Moat.Trio Moat.Mirror Moat.Spectral
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {U : Site L → J → ℝ} {T : Site L → J → Mirror.Op I (Site L)}
    {Z : Finset (Site L)} {ψ : Wave (Site L)} {ρ B f : Site L → ℝ}
    {r s d a b A M D δ : ℝ}

variable {K : Type} [Fintype K] {m n : K → Site L → ℝ} {c : K → ℝ}

variable {W : K → K → ℝ}


theorem jensen {p : K → ℝ} (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i ≤ 1) (a : K → ℝ) :
    (∑ i, a i * p i)^2 ≤ ∑ i, (a i)^2 * p i := by
  have he := sum_mul_sq_le_sq_mul_sq univ (fun i => a i * √(p i)) (fun i => √(p i))
  simp only [mul_assoc,←sq,mul_pow,sq_sqrt (hp _)] at he
  exact he.trans (mul_le_of_le_one_right (sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (hp _)) ht)

omit [Fintype K] in
theorem split_sq (hw : ∀ i j, W i j = W j i) (hb : ∀ i j, |W i j| ≤ 1)
    (hc : ∀ i, 0 < c i) (i j : K) :
    slope W c i j ^ 2 + slope W c j i ^ 2 ≤ 4 / (c i^2+c j^2) := by
  have := hc i
  rw [slope,slope,hw j i,add_comm (c j^2)]
  have he : W i j ^ 2 ≤ 1 := by rw [←sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hb _ _)
  field_simp
  linarith only [he]

def useSq (m n : K → Site L → ℝ) (k q : Site L) := ∑ i, m i k * (n i q)^2

def splitSq (W : K → K → ℝ) (c : K → ℝ) (m : K → Site L → ℝ) (k q : Site L) :=
  ∑ i, ∑ j, slope W c i j ^ 2 * (m i k * m j q)

omit [NeZero L] in
theorem use_le (W : K → K → ℝ) (c : K → ℝ) (hm : ∀ i k, 0 ≤ m i k)
    (ht : ∀ k, ∑ i, m i k ≤ 1) (k q : Site L) :
    useSq m (take W c m) k q ≤ splitSq W c m k q := by
  refine sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left
    (jensen (fun j => hm j q) (ht q) (slope W c i)) (hm i k)).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm ..

omit [NeZero L] in
theorem join (hw : ∀ i j, W i j = W j i) (hb : ∀ i j, |W i j| ≤ 1)
    (hc : ∀ i, 0 < c i) (hm : ∀ i k, 0 ≤ m i k) (ht : ∀ k, ∑ i, m i k ≤ 1)
    (k q : Site L) (ha : 0 ≤ a)
    (hh : ∀ i j, m i k ≠ 0 → m j q ≠ 0 → 4/(c i^2+c j^2) ≤ a) :
    useSq m (take W c m) k q + useSq m (take W c m) q k ≤ a := by
  refine (add_le_add (use_le W c hm ht k q) (use_le W c hm ht q k)).trans ?_
  rw [splitSq,splitSq]
  conv => lhs;rhs;rw [sum_comm]
  rw [←sum_add_distrib]
  refine le_trans ?_ (mul_le_of_le_one_right ha ((mul_le_of_le_one_left
    (sum_nonneg fun _ _ => hm _ q) (ht k)).trans (ht q)))
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [←sum_add_distrib,mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_comm (m j q),←add_mul]
  by_cases hi : m i k = 0
  · simp [hi]
  by_cases hj : m j q = 0
  · simp [hj]
  exact mul_le_mul_of_nonneg_right ((split_sq hw hb hc i j).trans (hh i j hi hj))
    (mul_nonneg (hm i k) (hm j q))

end Orbit
end Moat
