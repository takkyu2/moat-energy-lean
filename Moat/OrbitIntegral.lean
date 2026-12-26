module

public import Moat.OrbitSquares

/-! # The high diagonal summed at fixed pair momentum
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

open Chords
variable {R : ℝ}


def fuel (δ r : ℝ) (U : Site L → J → ℝ) (T : Site L → J → Mirror.Op I (Site L))
    (ψ : Wave (Site L)) := ∑ P, pairSum δ P * ‖beam r U T ψ P‖^2

theorem integrate (δ : ℝ) (f : Site L → ℝ) :
    ∑ k, ∑ q, inverse δ (k+q) q * f (k+q) = volume L * ∑ P, pairSum δ P * f P := by
  rw [sum_comm]
  have he (q : Site L) : (∑ k, inverse δ (k+q) q * f (k+q)) =
      ∑ P, inverse δ P q * f P :=
    Equiv.sum_comp (Equiv.addRight q) (fun P => inverse δ P q * f P)
  simp_rw [he]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [←sum_mul,pairSum,←mul_assoc,mul_div_cancel₀ _ (volume_pos L).ne']

omit [NeZero L] in
theorem radial (hw : ∀ i j, W i j = W j i) (hb : ∀ i j, |W i j| ≤ 1)
    (hc : ∀ i, 0 < c i) (hm : ∀ i k, 0 ≤ m i k) (ht : ∀ k, ∑ i, m i k ≤ 1)
    (ha : 0 < a) (hδ : 0 < δ)
    (hh : ∀ i k, m i k ≠ 0 → δ^2 + height k^2 ≤ a*c i^2)
    (k q : Site L) :
    useSq m (take W c m) k q + useSq m (take W c m) q k ≤ 4*a*inverse δ (k+q) q := by
  refine join hw hb hc hm ht _ _ (by unfold inverse; positivity) ?_
  intro i j hi hj
  have := hc i
  rw [inverse,add_sub_cancel_right,←div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [hh i k hi,hh j q hj,sq_nonneg δ]

omit [Nonempty I] in
theorem diagonals (r : ℝ) (U : Site L → J → ℝ) (T : Site L → J → Mirror.Op I (Site L))
    (m n : K → Site L → ℝ) (ψ : Wave (Site L)) :
    ∑ i, diagonal r U T (m i) (n i) ψ =
      ∑ k, ∑ q, useSq m n k q * ‖beam r U T ψ (k+q)‖^2 := by
  simp only [diagonal,useSq,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Nonempty I] in
theorem integrated (hw : ∀ i j, W i j = W j i) (hb : ∀ i j, |W i j| ≤ 1)
    (hc : ∀ i, 0 < c i) (hm : ∀ i k, 0 ≤ m i k) (ht : ∀ k, ∑ i, m i k ≤ 1)
    (ha : 0 < a) (hδ : 0 < δ)
    (hh : ∀ i k, m i k ≠ 0 → δ^2 + height k^2 ≤ a*c i^2)
    (r : ℝ) (U : Site L → J → ℝ) (T : Site L → J → Mirror.Op I (Site L))
    (ψ : Wave (Site L)) :
    ∑ i, diagonal r U T (m i) (take W c m i) ψ ≤
      2*a * (volume L * fuel δ r U T ψ) := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [diagonals,double _ _ (fun k q => by rw [add_comm k q]),←mul_assoc,←mul_assoc (2:ℝ) 2,
    show (2:ℝ)*2=4 by norm_num,fuel,←integrate]
  simp only [mul_sum,←mul_assoc]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right
    (radial hw hb hc hm ht ha hδ hh _ _) (sq_nonneg _)

end Orbit
end Moat
