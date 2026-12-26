module

public import Moat.TrioLog
public import Moat.TrioBlur
public import Moat.RayWindow

/-! # Uniform shell estimate from a regularized pair sum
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


open Chords Cloud
variable {δ s d : ℝ} {h : Site L → ℝ}

def band (d : ℝ) (h : Site L → ℝ) := average (Ray.law (part L d)) h

theorem fourier_cost (hd : 0 < d) (hd' : d ≤ 1/20) (hh : ∀ k, |h k| ≤ 1) :
    ∑ z, ‖Ray.kernel h (Ray.law (part L d)) z‖ ≤ 32/d := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have he : √(Spectral.area h) ≤ L := by
    refine sqrt_le_iff.mpr ⟨hl.le,?_⟩
    simpa only [one_pow,one_mul,card_univ,card_site,Nat.cast_pow] using
      Spectral.area_bound h (S:=univ) (fun k h => (h (mem_univ k)).elim) hh
  refine (Ray.kernel_le ..).trans ((mul_le_mul he (Ray.spread hd hd').2
    (sqrt_nonneg _) hl.le).trans_eq ?_)
  field_simp

theorem shell (hz : 0 < (Z.card:ℝ)) (hs : ∀ z ∈ Z, gap z 0 ≤ s)
    (hd : 0 < d) (hd' : d ≤ 1/20) (hh : ∀ k, |h k| ≤ 1)
    (hδ : 0 < δ) (hδ' : δ ≤ s)
    (hr : ∀ k, band d h k ≠ 0 → height k ≤ s) (hv : ∀ q, v q ≠ 0 → height q ≤ s)
    (hu : ∀ P, ∑ i, U P i ^ 2 ≤ A) (ha : 0 ≤ A)
    (ht : ∀ y w, ∑ i, ‖T y i w‖^2 ≤ M*‖w‖^2) (hm : 0 ≤ M)
    (hi : ∀ P, U P ≠ 0 → pairSum δ P ≤ D) (hD : 0 ≤ D) :
    crossed (smooth Z U) T (band d h) v / volume L ≤
      32/d * (51*s^2*(D*volume L)/Z.card) * A * M * ∑ q, ‖v q‖^2 := by
  have := volume_pos L
  refine (bound hz (expansion _ h) hu ha ht
    (log_degree hs hδ hδ' hr hv hD hi) (by positivity)).trans ?_
  gcongr
  exact fourier_cost hd hd' hh

end Trio
end Moat
