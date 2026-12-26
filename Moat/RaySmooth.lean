module

public import Moat.RayLoad
public import Moat.MirrorIdle
public import Moat.ScreenTotal

/-! # Cutoff in total momentum, preserving both independent channels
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


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def smooth (Z : Finset (Site L)) (d : ℝ) (v : Site L → E) (x : Site L) :=
  ∑ y, (K Z (thick L d) x y:ℂ) • v y

theorem hat_smooth (hz : Admissible d Z) (v : Site L → E) (k : Site L) :
    fourier (smooth Z d v) k = (Screen.χ Z d k:ℂ) • fourier v k := by
  simp only [smooth,fourier,smul_sum,smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [←sum_smul]
  have he := congrArg (conj : ℂ → ℂ) (Screen.K_plane hz y k)
  simp only [map_sum,map_mul,Complex.conj_ofReal,K_swap Z _ y] at he
  rw [← he]
  exact congrArg (· • v y) (sum_congr rfl fun _ _ => mul_comm ..)

theorem smooth_sum (hz : Admissible d Z) (v : Site L → E) :
    ∑ x, ‖smooth Z d v x‖^2 ≤ ∑ x, ‖v x‖^2 := by
  rw [←parseval,←parseval v]
  apply sum_le_sum
  intro k _
  rw [hat_smooth hz,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    Screen.χ,abs_of_nonneg (hz.values.1 k).1,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hz.values.1 k).1 (hz.values.1 k).2)

def filterTest (Z : Finset (Site L)) (d : ℝ) (T : Mirror.Test I L) : Mirror.Test I L :=
  fun x => ∑ y, (K Z (thick L d) x y:ℂ) • T y

omit [Nonempty I] [Fintype I] in
theorem filter_apply (Z : Finset (Site L)) (d : ℝ) (T : Mirror.Test I L)
    (x : Site L) (v : Wave (Space I (Site L))) :
    filterTest Z d T x v = smooth Z d (fun y => T y v) x := by
  simp only [filterTest,LinearMap.sum_apply,LinearMap.smul_apply,smooth]

omit [Nonempty I] in
theorem filter_idle (ht : ∀ x, idle r (T x)) (Z : Finset (Site L)) (d : ℝ) (x : Site L) :
    idle r (filterTest Z d T x) :=
  idle_sum _ fun y => (ht y).scale _

omit [Nonempty I] in
theorem filter_tag (Z : Finset (Site L)) (r d : ℝ) (T : Mirror.Test I L) :
    tag r (filterTest Z d T) = Screen.smooth Z d (tag r T) := by
  funext x
  apply LinearMap.ext
  intro v
  simp only [tag,compress,LinearMap.comp_apply,filter_apply,smooth,map_sum,map_smul,Screen.smooth_apply]

omit [Nonempty I] [Fintype I] in
theorem filter_bound (hz : Admissible d Z) (hb : ∀ x w, ‖T x w‖ ≤ b * ‖w‖)
    (x : Site L) (v : Wave (Space I (Site L))) :
    ‖filterTest Z d T x v‖ ≤ (4000000*b) * ‖v‖ := by
  rw [filter_apply,smooth,mul_assoc]
  have hp := (norm_nonneg _).trans (hb x v)
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hz.K_bound x) hp))
  rw [sum_mul]
  exact sum_le_sum fun y _ => by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb y _) (abs_nonneg _)

omit [Nonempty I] in
theorem filter_blend (Z : Finset (Site L)) (d r : ℝ) (H : J → Site L → ℝ)
    (A : J → Mirror.Test I L) (ψ : Wave (Site L)) (k : Site L) :
    blend r H (fun i => filterTest Z d (A i)) ψ k = smooth Z d (blend r H A ψ k) := by
  funext x
  simp only [blend,filter_apply,smooth,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm ..

omit [Nonempty I] in
theorem filter_load (hz : Admissible d Z) (r : ℝ) (H : J → Site L → ℝ)
    (A : J → Mirror.Test I L) (ψ : Wave (Site L)) :
    loadSq r H (fun i => filterTest Z d (A i)) ψ ≤ loadSq r H A ψ := by
  simp only [loadSq,filter_blend]
  exact sum_le_sum fun _ _ => smooth_sum hz _

end Ray
end Moat
