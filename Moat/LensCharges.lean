module

public import Moat.LocalWeight

/-! # Operator bounds and pair multipliers in sum normalization
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Lens
open Moat.Localized Moat.Spectral Moat.Dual
variable {L : ℕ} [NeZero L] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    {Z B : Finset (Site L)} {A D : ℝ}
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]


variable {U : Site L → J → I → ℝ} {T : Family L Unit I} {ψ : Wave (Site L)}

def flat (T : Family L Unit I) (x : Site L) (i : I) := T x () i

def acted (U : Site L → J → I → ℝ) (T : Family L Unit I) : Family L Unit J :=
  fun x _ j => mix U (flat T) x j

theorem flat_stable (h : Free T) : stable (flat T) := by
  intro x φ
  simpa only [flat,Fintype.sum_unique,one_mul] using h.1 x φ

omit [Fintype J] in
theorem separation (h : Free T) (U : Site L → J → I → ℝ)
    (g : J → Site L → ℝ) : Separate (acted U T) (copy false (packets g)) := by
  intro x _ j l φ
  simp only [acted,mix_apply,synthesize,fourier,map_sum,map_smul,flat,copy,h.2]

omit [NeZero L] in
theorem linear_CS (Z : Finset (Site L)) (u : Site L → ℝ) :
    (∑ z ∈ Z, u z)^2 ≤ Z.card * ∑ z ∈ Z, (u z)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq Z (fun _ => (1:ℝ)) u

omit [NeZero L] in
theorem span.blurred (h : span U A) (hz : 0 < (Z.card:ℝ)) : span (blur Z U) A := by
  intro p
  simp only [blur,div_pow,←sum_div]
  rw [div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun j _ => sum_le_sum fun i _ => linear_CS Z (fun z => U (p+z) j i)).trans ?_
  simp only [←mul_sum]
  conv => lhs;rhs;arg 2;ext j;rw [sum_comm]
  rw [sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => h (p+z)) hz.le).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

theorem square_charge (hU : span U A) (h : Free T) (hu : ‖ψ‖ = 1) :
    Dual.square (fun x l j => acted U T x l j (dyed ψ)) ≤ A * volume L := by
  have ha := (sum_nonneg fun j _ => sum_nonneg fun i _ => sq_nonneg _).trans (hU 0)
  simp only [Dual.square,acted,Fintype.sum_unique]
  rw [sum_comm]
  conv => lhs;arg 2;ext j;rw [←parseval]
  simp_rw [mix_spectrum]
  rw [sum_comm]
  refine (sum_le_sum fun p _ => hU.bound p
    (fun i => fourier (fun x => flat T x i (dyed ψ)) p)).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (profile_sum _ (view_bound h hu)) ha

theorem atom_spectrum (ψ : Wave (Site L)) (Y : Tag L) (k q : Site L) :
    Spectral.atom ψ Y k q =
      (⟪fourier (fun y => Y y (dyed ψ)) (k+q),
        (L:ℂ)⁻¹ • dyed (mode q (mode k ψ))⟫_ℂ).re := by
  simp only [Spectral.atom,dyed,leg,map_smul,fourier,sum_inner,Complex.re_sum,
    inner_smul_left,inner_smul_right,starRingEnd_self_apply,product_plane,div_eq_mul_inv,mul_assoc,mul_sum]
  exact sum_congr rfl fun x _ => by rw [mul_left_comm]

omit [Fintype J] in
theorem acted_atom (ψ : Wave (Site L)) (T : Family L Unit I) (U : Site L → J → I → ℝ)
    (j : J) (k q : Site L) :
    Spectral.atom ψ (fun x => acted U T x () j) k q =
      ∑ i, U (k+q) j i * Spectral.atom ψ (fun x => T x () i) k q := by
  simp only [atom_spectrum,acted,mix_spectrum,sum_inner,Complex.re_sum,
    inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,flat]

end Lens
end Moat
