module

public import Moat.StemModes

/-! # Exact direct test in physical variables including the plane normalization
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Stem

open Moat.Chords Moat.Mirror Moat.Spectral
variable {L : ℕ} [NeZero L] {I J E : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {k q p z : Site L} {r t w a b e δ σ α d B D : ℝ}
  {H : J → Site L → ℝ} {V : J → Mirror.Test I L} {T : Skein.Input L J E}
  {χ f μ : Site L → ℝ} {ψ : Wave (Site L)}
local notation "𝑉" => volume L

theorem plane_pair (r : ℝ) (V : Mirror.Test I L) (ψ : Wave (Site L)) (k p : Site L) :
    Spectral.atom ψ (tag r V) k p =
      (⟪fourier (fun y => V y (record I r ψ)) (k+p),
        record I r (mode p (mode k ψ))⟫_ℂ).re / L := by
  rw [Mirror.pair]
  simp only [leg,map_smul,Localized.product_plane,inner_smul_right,fourier,
    sum_inner,inner_smul_left,starRingEnd_self_apply,Complex.re_sum,sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [div_mul_eq_mul_div,← Complex.ofReal_natCast,Complex.div_ofReal_re]

theorem term (χ μ f : Site L → ℝ) (r : ℝ) (H : J → Site L → ℝ)
    (V : J → Mirror.Test I L) (ψ : Wave (Site L)) (k p : Site L) :
    (⟪front χ f (mean μ H) (input r V ψ) k p,
      (g (momentum k):ℂ) • record I r (mode p (mode k ψ))⟫_ℂ).re =
    ∑ j, χ (k+p)*(Ray.weighted μ (fun k => g (momentum k)*f k) (H j) k*f p) *
      Spectral.atom ψ (tag r (V j)) k p := by
  rw [front,blended]
  simp only [inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    sum_inner,Complex.re_sum,inner_smul_right,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [plane_pair]
  unfold input mean Ray.weighted
  ring

theorem direct (χ μ f : Site L → ℝ) (r : ℝ) (H : J → Site L → ℝ)
    (V : J → Mirror.Test I L) (ψ : Wave (Site L)) :
    Skein.direct r (front χ f (mean μ H) (input r V ψ)) ψ =
      Sieve.near χ r μ (fun k => g (momentum k)*f k) f H V ψ := by
  simp only [Skein.direct,term,Sieve.near,Spectral.bill]
  conv => rhs;rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end Stem
end Moat
