module

public import Moat.TrioLink

/-! # Separating the two frequency sums on each compatible pair
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Trio
open Moat.Lens
variable {L : ℕ} [NeZero L] {I : Type} [Fintype I]
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {U : Site L → I → ℝ} {T : Site L → I → E →ₗ[ℂ] F}
    {Z : Finset (Site L)} {v : Site L → E} {ρ : Site L → ℝ} {A M D : ℝ}

variable {c : Site L → ℂ}


def twist (v : Site L → E) (z q : Site L) := phase z q • v q

def expands (ρ : Site L → ℝ) (c : Site L → ℂ) := ∀ k, (ρ k:ℂ) = ∑ z, c z * phase z k

theorem chunk_twist (Z : Finset (Site L)) (U : Site L → I → ℝ)
    (T : Site L → I → E →ₗ[ℂ] F) (v : Site L → E) (t a z q : Site L) :
    chunk Z U T (twist v z) t a q = phase z q • chunk Z U T v t a q := by
  have he : Lens.strip Z a (twist v z) q = phase z q • Lens.strip Z a v q := by
    by_cases hq : a+q ∈ Z <;> simp [Lens.strip,twist,hq]
  simp only [chunk,he,map_smul,fourier,smul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    rw [smul_comm (phase z q),smul_comm (phase z q)]

theorem phase_split (z t p q : Site L) :
    phase z (t-p-q) = phase z t * conj (phase z p) * phase (-z) q := by
  rw [phase_comm (-z),phase_neg,phase_comm q z,sub_eq_add_neg,phase_add,phase_neg,
    sub_eq_add_neg,phase_add,phase_neg]

theorem resolution (hc : expands ρ c) (Z : Finset (Site L)) (U : Site L → I → ℝ)
    (T : Site L → I → E →ₗ[ℂ] F) (v : Site L → E) (t a b : Site L) :
    localSum Z U T ρ v t a b = ∑ z, (c z * phase z t *
      ⟪group Z U T (twist v z) t a,group Z U T (twist v (-z)) t b⟫_ℂ).re := by
  simp only [localSum,←Complex.re_ofReal_mul,hc _,sum_mul,Complex.re_sum]
  conv => lhs;arg 2;ext p;rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [group,group,sum_inner]
  simp only [inner_sum,chunk_twist,inner_smul_left,inner_smul_right,phase_split,
    mul_sum,Complex.re_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring_nf

theorem restrict (hc : expands ρ c) (Z : Finset (Site L)) (U : Site L → I → ℝ)
    (T : Site L → I → E →ₗ[ℂ] F) (v : Site L → E) (t a b : Site L) :
    localSum Z U T ρ v t a b = ∑ z, if links Z U ρ v t a b then (c z * phase z t *
      ⟪group Z U T (twist v z) t a,group Z U T (twist v (-z)) t b⟫_ℂ).re else 0 := by
  by_cases h : links Z U ρ v t a b
  · simp only [ite_eq_left h,resolution hc]
  simp [h,unlinked h T]

end Trio
end Moat
