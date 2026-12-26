module

public import Moat.MallowLimit

/-! # Removing the apparent singularity in the narrow window estimate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mallow
open LZ
variable {φ : Momentum → ℝ} {β : Transfer.Point → ℝ}
    {D R a a₀ τ p d ε x h w ν μ δ₀ τ₀ y r κ η : ℝ}
set_option exponentiation.threshold 5000
set_option maxHeartbeats 3000000

theorem cancel (D R p a₀ δ₀ : ℝ) :
    Lotus.loss D R p a₀ δ₀ 0 0 =
      D * (2*Lotus.area D*(400*D)^2*(4*4000000^2))*(δ₀^2+δ₀) := by
  simp only [Lotus.loss,Lotus.lack,mul_zero,zero_add,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,div_zero,add_zero]
  by_cases he : δ₀ = 0
  · simp [he]
  field_simp

theorem width_cont (φ : Momentum → ℝ) (β : Transfer.Point → ℝ)
    (D R τ p d ε a a₀ : ℝ) :
    Continuous (fun δ : ℝ => fee φ β D R τ p d ε 0 0 a 0 ε 0 δ 0 a₀ 0 1) := by
  simp only [fee,drift,cancel,side,extra,Cumin.loss,Cumin.cost,zero_div,mul_zero,
    zero_add,Cumin.rate]
  fun_prop

theorem signal_cont (φ : Momentum → ℝ) (β : Transfer.Point → ℝ)
    (D R τ p d ε δ a a₀ : ℝ) :
    Continuous (fun t : ℝ => fee φ β D R τ p d ε 0 0 a 0 ε 0 δ t a₀ 0 1) := by
  unfold fee drift Lotus.factor Lotus.loss Lotus.lack side extra Cumin.loss Cumin.cost
  fun_prop

end Mallow
end Moat
