module

public import Moat.LocalizedTransfer

/-! # Finite-frequency localization of a multiplier acting on an operator field
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Lens
open Moat.Localized Moat.Spectral Moat.Dual
variable {L : ℕ} [NeZero L] {I J H : Type} [Fintype I] [Fintype H]
    {Z B : Finset (Site L)} {A D : ℝ}
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]


def synthesize (v : Site L → E) (x : Site L) := ∑ p, plane p x • v p

theorem inversion (v : Site L → E) (k : Site L) :
    fourier (synthesize v) k = v k := by
  simp only [fourier,synthesize,smul_sum,smul_smul,mul_comm (conj _)]
  rw [sum_comm]
  simp [←sum_smul,plane_orth']

theorem factor (k q x : Site L) :
    conj (plane k x) * plane q x = (L:ℂ)⁻¹ * conj (plane (k-q) x) := by
  have h : plane (k-q) x = plane k x * conj (phase q x) := by
    rw [plane,plane,phase_comm (k-q),sub_eq_add_neg,phase_add,phase_neg,phase_comm x,phase_comm x]
    ring
  rw [h,map_mul,starRingEnd_self_apply]
  simp only [plane,div_eq_inv_mul]
  ring

theorem modulation (T : Site L → E →ₗ[ℂ] F) (φ : E) (k q : Site L) :
    fourier (fun x => T x (plane q x • φ)) k =
      (L:ℂ)⁻¹ • fourier (fun x => T x φ) (k-q) := by
  simp only [fourier,map_smul,smul_sum,smul_smul,factor]

theorem fourier_apply (T : Site L → E →ₗ[ℂ] F) (v : Site L → E) (k : Site L) :
    fourier (fun x => T x (synthesize v x)) k =
      ∑ q, (L:ℂ)⁻¹ • fourier (fun x => T x (v q)) (k-q) := by
  simp_rw [←modulation]
  simp only [synthesize,fourier,map_sum,smul_sum]
  rw [sum_comm]

def mix (U : Site L → J → I → ℝ) (T : Site L → I → E →ₗ[ℂ] F)
    (x : Site L) (j : J) : E →ₗ[ℂ] F :=
  ∑ p, plane p x • ∑ i, (U p j i:ℂ) • fourier (fun y => T y i) p

theorem mix_apply (U : Site L → J → I → ℝ) (T : Site L → I → E →ₗ[ℂ] F)
    (x : Site L) (j : J) (φ : E) :
    mix U T x j φ = synthesize (fun p => ∑ i, (U p j i:ℂ) •
      fourier (fun y => T y i φ) p) x := by
  simp only [mix,synthesize,fourier,LinearMap.sum_apply,LinearMap.smul_apply]

theorem mix_spectrum (U : Site L → J → I → ℝ) (T : Site L → I → E →ₗ[ℂ] F)
    (k : Site L) (j : J) (φ : E) :
    fourier (fun x => mix U T x j φ) k = ∑ i, (U k j i:ℂ) • fourier (fun y => T y i φ) k := by
  simp_rw [mix_apply]
  exact inversion _ k

def blur (Z : Finset (Site L)) (U : Site L → J → I → ℝ) (p : Site L) (j : J) (i : I) :=
  (∑ z ∈ Z, U (p+z) j i)/Z.card

def strip (Z : Finset (Site L)) (a : Site L) (v : Site L → E) (q : Site L) :=
  if a+q ∈ Z then v q else 0

theorem reindex (Z : Finset (Site L)) (U : Site L → ℝ) (k q : Site L) :
    (∑ z ∈ Z, U (k-q+z)) = ∑ a, if a+q ∈ Z then U (k+a) else 0 := by
  rw [←sum_filter]
  exact sum_bij' (fun z _ => z-q) (fun a _ => a+q)
    (fun _ h => mem_filter.mpr ⟨mem_univ _,by simpa using h⟩) (fun _ h => (mem_filter.mp h).2)
    (fun _ _ => by abel) (fun _ _ => by abel) (fun _ _ => by congr 1;abel)

theorem single_piece (hz : 0 < (Z.card:ℝ)) (U : Site L → J → I → ℝ)
    (T : Site L → I → E →ₗ[ℂ] F) (v : Site L → E) (k q : Site L) (j : J) :
    (Z.card:ℂ) • fourier (fun x => mix (blur Z U) T x j (v q)) (k-q) =
      ∑ a, ∑ i, (U (k+a) j i:ℂ) • fourier (fun x => T x i (strip Z a v q)) (k-q) := by
  have he : (Z.card:ℂ) ≠ 0 := by exact_mod_cast (by exact_mod_cast hz.ne' : Z.card ≠ 0)
  rw [mix_spectrum,smul_sum,sum_comm (f:=fun a i =>
    (U (k+a) j i:ℂ) • fourier (fun x => T x i (strip Z a v q)) (k-q))]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul,blur,Complex.ofReal_div,Complex.ofReal_natCast,mul_div_cancel₀ _ he,
    reindex Z (fun p => U p j i) k q,Complex.ofReal_sum,sum_smul]
  exact sum_congr rfl fun a _ => by
    by_cases hh : a+q ∈ Z <;> simp [strip,hh,fourier]

theorem pieces (hz : 0 < (Z.card:ℝ)) (U : Site L → J → I → ℝ)
    (T : Site L → I → E →ₗ[ℂ] F) (v : Site L → E) (k : Site L) (j : J) :
    (Z.card:ℂ) • fourier (fun x => mix (blur Z U) T x j (synthesize v x)) k =
      ∑ a, ∑ i, (U (k+a) j i:ℂ) • fourier
        (fun x => T x i (synthesize (strip Z a v) x)) k := by
  rw [fourier_apply (fun x => mix (blur Z U) T x j),smul_sum]
  simp_rw [smul_comm (Z.card:ℂ),single_piece hz,smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [fourier_apply (fun x => T x i),smul_sum]
  exact sum_congr rfl fun q _ => smul_comm _ _ _

end Lens
end Moat
