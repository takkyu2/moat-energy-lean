module

public import Moat.TrioSchur

/-! # Exact support of the crossed normal term on translated frequency cells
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


def links (Z : Finset (Site L)) (U : Site L → I → ℝ) (ρ : Site L → ℝ)
    (v : Site L → E) (t a b : Site L) : Prop :=
  U (t+a) ≠ 0 ∧ U (t+b) ≠ 0 ∧ ∃ p q, a+p ∈ Z ∧ b+q ∈ Z ∧
    v p ≠ 0 ∧ v q ≠ 0 ∧ ρ (t-p-q) ≠ 0

omit [Fintype I] [NeZero L] [InnerProductSpace ℂ E] in
theorem flip (Z : Finset (Site L)) (U : Site L → I → ℝ) (ρ : Site L → ℝ)
    (v : Site L → E) (t a b : Site L) :
    links Z U ρ v t a b ↔ links Z U ρ v t b a := by
  have he : ∀ a b, links Z U ρ v t a b → links Z U ρ v t b a := by
    rintro i j ⟨hi,hj,p,q,hp,hq,h₁,h₂,h⟩
    exact ⟨hj,hi,q,p,hq,hp,h₂,h₁,by rwa [sub_right_comm]⟩
  exact ⟨he _ _,he _ _⟩

theorem active {t a q : Site L} (h : chunk Z U T v t a q ≠ 0) :
    U (t+a) ≠ 0 ∧ a+q ∈ Z ∧ v q ≠ 0 := by
  refine ⟨fun he => ?_,by_contra fun he => ?_,fun he => ?_⟩
  · simp [chunk,he] at h
  · simp [chunk,Lens.strip,he,fourier] at h
  · simp [chunk,Lens.strip,he,fourier] at h

def localSum (Z : Finset (Site L)) (U : Site L → I → ℝ) (T : Site L → I → E →ₗ[ℂ] F)
    (ρ : Site L → ℝ) (v : Site L → E) (t a b : Site L) :=
  ∑ p, ∑ q, ρ (t-p-q) * (⟪chunk Z U T v t a p,chunk Z U T v t b q⟫_ℂ).re

theorem unlinked {t a b : Site L} (h : ¬links Z U ρ v t a b) (T : Site L → I → E →ₗ[ℂ] F) :
    localSum Z U T ρ v t a b = 0 := by
  apply sum_eq_zero
  intro p _
  apply sum_eq_zero
  intro q _
  by_cases ha : chunk Z U T v t a p = 0
  · simp [ha]
  by_cases hb : chunk Z U T v t b q = 0
  · simp [hb]
  obtain ⟨hi,hp,h₁⟩ := active ha
  obtain ⟨hj,hq,h₂⟩ := active hb
  exact mul_eq_zero_of_left (by_contra fun he => h ⟨hi,hj,p,q,hp,hq,h₁,h₂,he⟩) _

def centered (U : Site L → I → ℝ) (T : Site L → I → E →ₗ[ℂ] F)
    (ρ : Site L → ℝ) (v : Site L → E) (t : Site L) :=
  ∑ p, ∑ q, ρ (t-p-q) * (⟪field U T (t-p) (v p),field U T (t-q) (v q)⟫_ℂ).re

theorem localize (hz : 0 < (Z.card:ℝ)) (U : Site L → I → ℝ)
    (T : Site L → I → E →ₗ[ℂ] F) (ρ : Site L → ℝ) (v : Site L → E) (t : Site L) :
    (Z.card:ℝ)^2 * centered (smooth Z U) T ρ v t =
      ∑ a, ∑ b, localSum Z U T ρ v t a b := by
  have he (p q : Site L) :
      (Z.card:ℝ)^2 * (ρ (t-p-q) *
        (⟪field (smooth Z U) T (t-p) (v p),field (smooth Z U) T (t-q) (v q)⟫_ℂ).re) =
      ∑ a, ∑ b, ρ (t-p-q) *
        (⟪chunk Z U T v t a p,chunk Z U T v t b q⟫_ℂ).re := by
    rw [mul_left_comm,←Complex.re_ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
      sq,mul_assoc,←inner_smul_right]
    rw [show ∀ x : ℂ, (Z.card:ℂ) * x = conj (Z.card:ℂ) * x by simp,←inner_smul_left]
    rw [cell hz,cell hz,sum_inner]
    simp only [inner_sum,Complex.re_sum,mul_sum]
  rw [centered,mul_sum]
  simp only [mul_sum,he]
  exact Localized.reorder _

end Trio
end Moat
