module

public import Moat.Sieve

/-! # The test preserves the free modes and contracts the creation cost
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Sieve
open Moat.Spectral Moat.Dual Moat.Mirror
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {r a b c d t s : ℝ} {ψ : Wave (Site L)} {f g h p q : Site L → ℝ}
    {T U : Mirror.Test I L}

variable {H : J → Site L → ℝ} {A : J → Mirror.Test I L}

open Moat.Cloud
variable {Z : Finset (Site L)}


variable {σ : Site L → ℝ}

def filterTest (σ : Site L → ℝ) (T : Mirror.Test I L) : Mirror.Test I L :=
  fun x => ∑ y, packet σ x y • T y

omit [Nonempty I] [Fintype I] in
theorem filter_apply (σ : Site L → ℝ) (T : Mirror.Test I L)
    (x : Site L) (v : Wave (Space I (Site L))) :
    filterTest σ T x v = smooth σ (fun y => T y v) x := by
  simp only [filterTest,LinearMap.sum_apply,LinearMap.smul_apply,smooth]

omit [Nonempty I] in
theorem filter_idle (ht : ∀ x, idle r (T x)) (σ : Site L → ℝ) (x : Site L) :
    idle r (filterTest σ T x) :=
  idle_sum _ fun y => (ht y).scale _

omit [Nonempty I] in
theorem filter_tag (σ : Site L → ℝ) (r : ℝ) (T : Mirror.Test I L) :
    tag r (filterTest σ T) = mask σ (tag r T) := by
  funext x
  apply LinearMap.ext
  intro v
  simp only [tag,compress,LinearMap.comp_apply,filter_apply,smooth,map_sum,map_smul,mask,LinearMap.sum_apply,LinearMap.smul_apply]

omit [Nonempty I] [Fintype I] in
theorem filter_bound (hz : Bounded σ) (hb : ∀ x w, ‖T x w‖ ≤ b * ‖w‖)
    (x : Site L) (v : Wave (Space I (Site L))) :
    ‖filterTest σ T x v‖ ≤ (4000000*b) * ‖v‖ := by
  rw [filter_apply,smooth,mul_assoc]
  have hp := (norm_nonneg _).trans (hb x v)
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hz.price x) hp))
  rw [sum_mul]
  exact sum_le_sum fun y _ => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb y _) (norm_nonneg _)

omit [Nonempty I] in
theorem filter_blend (σ : Site L → ℝ) (r : ℝ) (H : J → Site L → ℝ)
    (A : J → Mirror.Test I L) (ψ : Wave (Site L)) (k : Site L) :
    Ray.blend r H (fun i => filterTest σ (A i)) ψ k = smooth σ (Ray.blend r H A ψ k) := by
  funext x
  simp only [Ray.blend,filter_apply,smooth,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm ..

omit [Nonempty I] in
theorem filter_load (hz : Bounded σ) (r : ℝ) (H : J → Site L → ℝ)
    (A : J → Mirror.Test I L) (ψ : Wave (Site L)) :
    Ray.loadSq r H (fun i => filterTest σ (A i)) ψ ≤ Ray.loadSq r H A ψ := by
  simp only [Ray.loadSq,filter_blend]
  exact sum_le_sum fun _ _ => smooth_sum hz _

end Sieve
end Moat
