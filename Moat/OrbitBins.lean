module

public import Moat.OrbitBill

/-! # The symmetric two-leg multiplier with a constant payoff in each radial bin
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


def slope (W : K → K → ℝ) (c : K → ℝ) (i j : K) :=
  W i j * (2*c i/(c i^2+c j^2))

def take (W : K → K → ℝ) (c : K → ℝ) (m : K → Site L → ℝ) (i : K) (q : Site L) :=
  ∑ j, slope W c i j * m j q

def cover (W : K → K → ℝ) (m : K → Site L → ℝ) (k q : Site L) :=
  ∑ i, ∑ j, W i j * (m i k * m j q)

def directed (W : K → K → ℝ) (c : K → ℝ) (m : K → Site L → ℝ) (k q : Site L) :=
  ∑ i, m i k * (c i * take W c m i q)

omit [Fintype K] in
theorem halves (hw : ∀ i j, W i j = W j i) (hc : ∀ i, 0 < c i) (i j : K) :
    c i * slope W c i j + c j * slope W c j i = 2 * W i j := by
  have := hc i
  rw [slope,slope,hw j i,add_comm (c j^2)]
  field_simp

omit [NeZero L] in
theorem recover (hw : ∀ i j, W i j = W j i) (hc : ∀ i, 0 < c i) (m : K → Site L → ℝ)
    (k q : Site L) :
    directed W c m k q + directed W c m q k = 2*cover W m k q := by
  simp only [directed,take,cover,mul_sum]
  conv => lhs;rhs;rw [sum_comm]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  linear_combination m i k * m j q * halves hw hc i j

theorem double {X : Type} [Fintype X] (f g : X → X → ℝ) (hg : ∀ k q, g k q = g q k) :
    2 * (∑ k, ∑ q, f k q * g k q) =
      ∑ k, ∑ q, (f k q + f q k) * g k q := by
  simp only [add_mul,sum_add_distrib,two_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [hg]

def test (r : ℝ) (U : Site L → J → ℝ) (T : Site L → J → Mirror.Op I (Site L))
    (F : Site L → Site L → ℝ) (ψ : Wave (Site L)) :=
  ∑ k, ∑ q, F k q * line r U T ψ k q

omit [Nonempty I] in
theorem value (hw : ∀ i j, W i j = W j i) (hc : ∀ i, 0 < c i)
    (r : ℝ) (U : Site L → J → ℝ) (T : Site L → J → Mirror.Op I (Site L))
    (m : K → Site L → ℝ) (ψ : Wave (Site L)) :
    bill r U T m (take W c m) c ψ = test r U T (cover W m) ψ := by
  have he : bill r U T m (take W c m) c ψ = test r U T (directed W c m) ψ := by
    simp only [test,bill,directed,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he,test,test]
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [double _ _ (symmetric r U T ψ)]
  simp only [recover hw hc,mul_assoc,mul_sum]

end Orbit
end Moat
