module

public import Moat.OrbitSource

/-! # Bound for a radial window, uniform in its scale relative to the lower cutoff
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


variable {h : K → Site L → ℝ}

def overhead (Z : Finset (Site L)) (d δ R D A M : ℝ) (ψ : Wave (Site L)) :=
  6528 * R^2 * D * (volume L / Z.card) * A * M * kinetic ψ / (d * δ^2)

theorem normal (hr : 1 < r)
    (hz : 0 < (Z.card:ℝ)) (hs : ∀ z ∈ Z, gap z 0 ≤ δ)
    (hd : 0 < d) (hd' : d ≤ 1/20) (hh : ∀ i k, |h i k| ≤ 1)
    (he : ∀ i, m i = Trio.band d (h i))
    (hδ : 0 < δ) (hc : ∀ i, 0 < c i) (hR : ∀ i, δ ≤ R*c i)
    (hm : ∀ i k, 0 ≤ m i k) (ht : ∀ k, ∑ i, m i k ≤ 1)
    (ha : ∀ i k, m i k ≠ 0 → δ ≤ height k)
    (hg : ∀ i k, m i k ≠ 0 → height k ≤ R*c i)
    (hb : ∀ i j, |W i j| ≤ 1)
    (hl : ∀ i j k, W i j ≠ 0 → m j k ≠ 0 → height k ≤ R*c i)
    (hu : ∀ P, ∑ i, U P i ^ 2 ≤ A) (hA : 0 ≤ A)
    (hp : ∀ y w, ∑ i, ‖T y i w‖^2 ≤ M*‖w‖^2) (hM : 0 ≤ M)
    (hi : ∀ P, U P ≠ 0 → pairSum δ P ≤ D) (hD : 0 ≤ D)
    (i : K) (ψ : Wave (Site L)) :
    crossed (smooth Z U) T (m i) (source I r (take W c m i) ψ) / volume L ≤
      overhead Z d δ R D A M ψ := by
  have hl' (q : Site L) := take_range (i:=i) (q:=q) ha hl
  have hv (q : Site L) (hq : source I r (take W c m i) ψ q ≠ 0) : height q ≤ R*c i := by
    apply (hl' q _).2
    intro e
    simp [e,source] at hq
  have he' : ∀ k, Trio.band d (h i) k ≠ 0 → height k ≤ R*c i := by
    rw [←he i]
    exact hg i
  have hq := Trio.shell hz (fun z h => (hs z h).trans (hR i)) hd hd' (hh i)
    hδ (hR i) he' hv hu hA hp hM hi hD
  rw [←he i,source_norm I hr] at hq
  have := volume_pos L
  refine hq.trans ((mul_le_mul_of_nonneg_left (take_mass hb hc hm ht hδ ha i ψ)
    (by positivity)).trans_eq ?_)
  have := hc i
  rw [overhead]
  field_simp
  ring

end Orbit
end Moat
