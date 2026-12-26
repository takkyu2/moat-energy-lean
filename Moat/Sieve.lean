module

public import Moat.RayLimit

/-! # Filtering with an arbitrary real momentum multiplier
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
open Moat.Record Moat.Localized

structure Bounded (σ : Site L → ℝ) : Prop where
  unit : Across.UnitMask σ
  price : ∀ x, ∑ y, ‖packet σ x y‖ ≤ 4000000

theorem screen (h : Admissible r Z) : Bounded (Screen.χ Z r) := by
  refine ⟨h.values.1,fun x => ?_⟩
  simpa only [Screen.χ,thick,←K_real h.1 (disk_reflects L (10*r)),Complex.norm_real,
    Real.norm_eq_abs] using h.K_bound x

theorem swap (σ : Site L → ℝ) (x y : Site L) :
    conj (packet σ x y) = packet σ y x := by
  simp only [packet,map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => by ring

def mask (σ : Site L → ℝ) (T : Tag L) : Tag L :=
  fun x => ∑ y, packet σ x y • T y

theorem leg_sum (σ : Site L → ℝ) (ψ : Wave (Site L)) (y k q : Site L) :
    ∑ x, packet σ y x • dyed (leg ψ x k q) =
      (σ (k+q):ℂ) • dyed (leg ψ y k q) := by
  simp only [dyed,leg,map_smul,smul_smul,←sum_smul,product_plane,←mul_div_assoc,
    ←sum_div,Screen.packet_plane]

theorem atom (σ : Site L → ℝ) (ψ : Wave (Site L)) (T : Tag L) (k q : Site L) :
    Spectral.atom ψ (mask σ T) k q = σ (k+q)*Spectral.atom ψ T k q := by
  simp only [Spectral.atom,mask,LinearMap.sum_apply,LinearMap.smul_apply,sum_inner,
    inner_smul_left,swap,Complex.re_sum,←inner_smul_right]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun y _ => by
    rw [←Complex.re_sum,←inner_sum,leg_sum,inner_smul_right,Complex.re_ofReal_mul]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def smooth (σ : Site L → ℝ) (v : Site L → E) (x : Site L) :=
  ∑ y, packet σ x y • v y

theorem hat_smooth (σ : Site L → ℝ) (v : Site L → E) (k : Site L) :
    fourier (smooth σ v) k = (σ k:ℂ) • fourier v k := by
  simp only [smooth,fourier,smul_sum,smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [←sum_smul]
  have he := congrArg (conj : ℂ → ℂ) (Screen.packet_plane σ y k)
  simp only [map_sum,map_mul,Complex.conj_ofReal,swap] at he
  rw [←he]
  exact congrArg (· • v y) (sum_congr rfl fun _ _ => mul_comm ..)

theorem smooth_sum (hz : Bounded σ) (v : Site L → E) :
    ∑ x, ‖smooth σ v x‖^2 ≤ ∑ x, ‖v x‖^2 := by
  rw [←parseval,←parseval v]
  apply sum_le_sum
  intro k _
  rw [hat_smooth,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hz.unit k).1,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hz.unit k).1 (hz.unit k).2)

end Sieve
end Moat
