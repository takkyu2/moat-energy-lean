module

public import Moat.ReedFront
public import Moat.LadderSync
public import Moat.LadderScalar

/-! # Label multipliers for the transverse pair
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Canopy
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan
open Moat.Ladder Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}


def weightBy (M : Family L Unit (Site L)) (m : Site L → ℝ) : Family L Unit (Site L) :=
  fun x o k => (m k : ℂ) • M x o k

theorem weight_free (hm : Free M) (hg : UnitMask g) : Free (weightBy M g) := by
  refine ⟨fun x φ => ?_,fun x o k f φ => ?_⟩
  · refine le_trans ?_ (hm.1 x φ)
    refine sum_le_sum fun o _ => sum_le_sum fun k _ => ?_
    rw [weightBy,LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hg k).1]
    exact pow_le_pow_left₀ (mul_nonneg (hg k).1 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (hg k).2) _
  rw [weightBy,LinearMap.smul_apply,map_smul,hm.2,LinearMap.smul_apply]

theorem weight_atom (ψ : Wave (Site L)) (T : Tag L) (a : ℝ) (k q : Site L) :
    Spectral.atom ψ (fun x => (a : ℂ) • T x) k q = a * Spectral.atom ψ T k q := by
  simp only [Spectral.atom,LinearMap.smul_apply,inner_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul,mul_sum]

theorem weight_line (M : Family L Unit (Site L)) (ψ : Wave (Site L))
    (m f : Site L → ℝ) (F : Site L → Site L → ℝ) :
    line (weightBy M m) ψ f F = line M ψ f (fun i k => m i * F i k) := by
  unfold line bill weightBy
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => sum_congr rfl fun q _ => ?_
  rw [weight_atom,rank,rank]
  ring

theorem line_sub (M : Family L Unit (Site L)) (ψ : Wave (Site L)) (f : Site L → ℝ)
    (F G : Site L → Site L → ℝ) :
    line M ψ f (fun i k => F i k-G i k) = line M ψ f F - line M ψ f G := by
  simp only [line,bill,rank,mul_sub,sub_mul,sum_sub_distrib]

end Canopy
end Moat
