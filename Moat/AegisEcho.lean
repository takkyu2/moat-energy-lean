module

public import Moat.AegisSign

/-! # A canonical spatial channel with a vacuum on the omitted frequencies
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aegis

open Moat.Spectral Moat.Mirror Moat.Guard
variable {L : ℕ} [NeZero L] {X I : Type} [Fintype X] [Fintype I]
    {S : Finset (Site L)} {a b r : ℝ}

def half (u v : X → ℂ) := scale (1/2) (u+v)

theorem half_overlap (u v g : X → ℂ) :
    overlap (half u v) g = ((1/2:ℝ):ℂ)*(overlap u g + overlap v g) := by
  rw [half,overlap_scale]
  simp only [overlap,Pi.add_apply,add_mul,sum_add_distrib]

theorem overlap_half (u v g : X → ℂ) :
    overlap g (half u v) = ((1/2:ℝ):ℂ)*(overlap g u + overlap g v) := by
  rw [half,right_scale]
  simp only [overlap,Pi.add_apply,map_add,mul_add,sum_add_distrib]

theorem half_lower (u v : X → ℂ) (φ : Wave X) :
    lower (half u v) φ = ((1/2:ℝ):ℂ) • (lower u φ + lower v φ) := by
  rw [half,lower_scale,lower_add,LinearMap.add_apply]

def echo (A B : (Site L → ℂ) → X → ℂ) (S : Finset (Site L)) (x : Site L) :=
  half (A (packet (fun _ => 1) x)) (B (packet (sign S) x))

theorem echo_gram {A B : (Site L → ℂ) → X → ℂ}
    (hA : ∀ f g, overlap (A f) (A g) = (2*a:ℂ)*overlap f g)
    (hB : ∀ f g, overlap (B f) (B g) = (2*a:ℂ)*overlap f g)
    (h : ∀ f g, overlap (A f) (B g) = 0) (S : Finset (Site L)) :
    Cradle.Canon (echo A B S) a := by
  have h' (f g : Site L → ℂ) := Record.orth_rev (h g f)
  intro x y
  simp only [echo,half_overlap,overlap_half,hA,hB,h,h',full_gram,sign_gram]
  by_cases hx : x = y <;> simp [hx] <;> ring

theorem echo_lower {A B : (Site L → ℂ) → X → ℂ}
    (R : Wave (Site L) →ₗ[ℂ] Wave X) (ψ : Wave (Site L))
    (hA : ∀ f, lower (A f) (R ψ) = R (lower f ψ))
    (hB : ∀ f, lower (B f) (R ψ) = R (lower f ψ))
    (S : Finset (Site L)) (x : Site L) :
    lower (echo A B S x) (R ψ) = R (lower (packet (high S) x) ψ) := by
  rw [echo,half_lower,hA,hB,←split_packet S x,lower_scale,lower_add,LinearMap.add_apply,
    map_smul,map_add]

end Aegis
end Moat
