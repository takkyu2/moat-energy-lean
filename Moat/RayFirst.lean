module

public import Moat.RaySmooth

/-! # Bound for the first term under the near-zero total momentum cutoff
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ray
open Moat.Spectral Moat.Dual Moat.Mirror
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {r a b c d t s : ℝ} {ψ : Wave (Site L)} {f g h p q : Site L → ℝ}
    {T U : Mirror.Test I L}

variable {H : J → Site L → ℝ} {A : J → Mirror.Test I L}

open Moat.Cloud
variable {Z : Finset (Site L)}


variable {μ : Site L → ℝ}

def near (Z : Finset (Site L)) (d r : ℝ) (μ e f : Site L → ℝ) (H : J → Site L → ℝ)
    (A : J → Mirror.Test I L) (ψ : Wave (Site L)) :=
  ∑ i, bill (Spectral.atom ψ (tag r (A i)))
    (fun k q => Screen.χ Z d (k+q) * (weighted μ e (H i) k * f q))

omit [Nonempty I] in
theorem near_eq (hz : Admissible d Z) (r : ℝ) (μ e f : Site L → ℝ) (H : J → Site L → ℝ)
    (A : J → Mirror.Test I L) (ψ : Wave (Site L)) :
    near Z d r μ e f H A ψ = work r μ e f H (fun i => filterTest Z d (A i)) ψ := by
  simp only [near,work,filter_tag,bill,Screen.atom_smooth hz,rank]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem first_near (hz : Admissible d Z) (hr : 1 < r) (hf : ∀ q, |f q| ≤ 1)
    (ht : ∀ i x, idle r (A i x)) (hb : ∀ i x w, ‖A i x w‖ ≤ b*‖w‖)
    (hp : ∀ t, 0 ≤ μ t) (hm : ∑ t, μ t = 1)
    (e : Site L → ℝ) (H : J → Site L → ℝ) (ψ : Wave (Site L)) :
    (near Z d r μ e f H A ψ)^2 ≤
      budget r (4000000*b) μ f H A ψ * Spectral.mass ψ e := by
  rw [near_eq hz]
  refine (first hr hf (fun i => filter_idle (ht i) Z d)
    (fun i => filter_bound hz (hb i)) hp hm e H ψ).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Spectral.mass_nonneg _ _)
  have hr' := zero_lt_one.trans hr
  have hv := volume_pos L
  exact add_le_add (mul_le_mul_of_nonneg_left (filter_load hz ..) (by positivity)) le_rfl

end Ray
end Moat
