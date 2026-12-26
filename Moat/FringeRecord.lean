module

public import Moat.Fringe
public import Moat.MirrorIdle

/-! # Exact reduction of the full-space line to a two-color test
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fringe
open Moat.Chords Moat.Mirror Moat.Spectral
variable {L N : ℕ} [NeZero L] {k q p : Site L} {Z S R : Finset (Site L)}
    {x z α t u a b r d A M C : ℝ} {ψ : Wave (Site L)} {f g : Site L → ℝ}

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {W : Site L → J → ℝ} {T : Site L → J → Op I (Site L)}
    {σ : Repulsion}


def pack (r M : ℝ) (T : Site L → J → Op I (Site L)) : Family L Unit J :=
  fun y _ j => compress r ((((√M)⁻¹:ℝ):ℂ) • T y j)

theorem free (hr : 1 < r) (hm : 0 < M) (hi : ∀ y j, idle r (T y j))
    (hb : ∀ y v, ∑ j, ‖T y j v‖^2 ≤ M*‖v‖^2) :
    Free (pack r M T) := by
  change Free (fun y (_:Unit) j => compress r ((((√M)⁻¹:ℝ):ℂ) • T y j))
  refine Mirror.free hr (T:=fun y (_:Unit) j => ((((√M)⁻¹:ℝ):ℂ) • T y j))
    (fun y _ j => (hi y j).scale _) ?_
  intro y v
  simp only [Fintype.sum_unique,LinearMap.smul_apply,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,sq_sqrt hm.le,←mul_sum,one_mul]
  rw [inv_mul_le_iff₀ hm]
  exact hb _ _

omit [Nonempty I] in
theorem read (r M : ℝ) (T : Site L → J → Op I (Site L)) (W : Site L → J → ℝ)
    (Z : Finset (Site L)) (ψ : Wave (Site L)) (k q : Site L) :
    bundle ψ (pack r M T) (smear Z (Lens.raw W)) k q =
      (√M)⁻¹ * Orbit.line r (Trio.smooth Z W) T ψ k q := by
  simp only [bundle,Fintype.sum_unique,pack,smear_value,Lens.raw,add_right_comm k _ q,
    Orbit.line,Trio.smooth,Lens.blur,Trio.row,tag,Spectral.atom,compress,LinearMap.comp_apply,
    LinearMap.smul_apply,map_smul,inner_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul,mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
  ring

end Fringe
end Moat
