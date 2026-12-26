module

public import Moat.OrbitPrice

/-! # Weighted transfer of a whole set of disjoint or overlapping radial windows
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


def bill (r : ℝ) (U : Site L → J → ℝ) (T : Site L → J → Mirror.Op I (Site L))
    (m n : K → Site L → ℝ) (c : K → ℝ) (ψ : Wave (Site L)) :=
  ∑ i, ∑ k, m i k * (c i * ∑ q, n i q * line r U T ψ k q)

def debit (m : K → Site L → ℝ) (c : K → ℝ) (ψ : Wave (Site L)) :=
  ∑ i, ∑ k, m i k * (c i ^ 2 * ‖mode k ψ‖^2)

theorem charge (hr : 1 < r) (hm : ∀ i k, 0 ≤ m i k)
    (U : Site L → J → ℝ) (T : Site L → J → Mirror.Op I (Site L))
    (n : K → Site L → ℝ) (c : K → ℝ) (ψ : Wave (Site L)) :
    (bill r U T m n c ψ)^2 ≤
      (∑ i, price r U T (m i) (n i) ψ / volume L) * debit m c ψ := by
  let x (i : K) (k : Site L) :=
    ((√(m i k):ℂ)*(L:ℂ)⁻¹) • outgoing r U T (n i) ψ k
  let y (i : K) (k : Site L) :=
    ((√(m i k):ℂ)*c i) • record I r (mode k ψ)
  have he : bill r U T m n c ψ = ∑ i, ∑ k, (⟪x i k,y i k⟫_ℂ).re := by
    simp_rw [bill,output hr]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [←Complex.re_ofReal_mul,←Complex.re_ofReal_mul]
    simp only [x,y,inner_smul_right,inner_smul_left,map_mul,map_inv₀,map_natCast,Complex.conj_ofReal]
    congr 1
    rw [show (m i k:ℂ) = (√(m i k):ℂ)^2 by rw [←Complex.ofReal_pow,sq_sqrt (hm i k)]]
    ring
  rw [he]
  refine (Dual.re_array_bound x y).trans_eq ?_
  simp only [x,y,price,debit,norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_inv,
    Complex.norm_natCast,mul_pow,sq_abs,sq_sqrt (hm _ _),preserve I hr,volume,sum_div,inv_pow]
  congr 1
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp only [mul_assoc]

end Orbit
end Moat
