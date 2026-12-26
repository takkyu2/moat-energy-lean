module

public import Moat.YuccaPresent
public import Moat.YuccaChoose

/-! # The response loss can be made arbitrarily small before fixing the density
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Yucca
open Moat.Mallow
open LZ
variable {φ : Momentum → ℝ} {β : Transfer.Point → ℝ}
    {D R a a₀ τ p d ε x h w ν μ δ₀ τ₀ y r κ η : ℝ}
set_option exponentiation.threshold 5000
set_option maxHeartbeats 3000000

theorem settle {ι : Type*} {l : Filter ι} {W Y : ι → ℝ}
    (hκ : 0 < κ) (he : Cumin.loss D R δ₀ τ₀ ≤ κ/10000)
    (hw : Tendsto W l (𝓝 0)) (hy : Tendsto Y l atTop) :
    ∀ᶠ i in l, Yucca.rate D R δ₀ τ₀ (W i) (Y i) ≤ κ := by
  let f : ℝ × ℝ → ℝ := fun p =>
    160*(tariff (16*R*p.1) (Cumin.loss D R δ₀ τ₀) (Hemp.constant D)+endpoint D*p.1) +
      768*(Yucca.size D δ₀ τ₀*p.2^2)
  have hf : Continuous f := by unfold f tariff;fun_prop
  have hi : f (0,0) < κ := by
    unfold f tariff
    dsimp only
    linarith only [he,hκ]
  have ht := (hf.tendsto (0,0)).comp (hw.prodMk_nhds (tendsto_inv_atTop_zero.comp hy))
  filter_upwards [ht.eventually (gt_mem_nhds hi)] with i h
  simpa only [Yucca.rate,Function.comp_apply,f,inv_pow,div_eq_mul_inv] using le_of_lt h

end Yucca
end Moat
