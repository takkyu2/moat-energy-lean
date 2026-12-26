module

public import Moat.MallowResult
public import Moat.PecanChoose

/-! # The first two limits in the joint price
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

def first (D R a τ : ℝ) :=
  Pecan.first D τ + 18*(1+16*R)^2*(Cotton.front a τ*Mica.extra)

def residual (D a τ : ℝ) :=
  18*(Cotton.front a τ*Aloe.main D 0 0) + 2*τ*Hemp.constant D/8

def second (D a τ : ℝ) := Pecan.second D τ + residual D a τ

theorem rate_zero (D R a τ : ℝ) :
    Tendsto (fun p => rate D R a τ p 0) (𝓝[>] (0:ℝ)) (𝓝 (first D R a τ)) := by
  have hh := ((Loam.vanishes.const_mul (1/τ)).const_add
    (Cotton.front a τ*Mica.extra)).const_mul (18*(1+16*R)^2)
  simpa [rate,first,Aloe.rate] using (Pecan.rate_zero D τ).add hh

theorem at_zero (φ : Momentum → ℝ) (β : Transfer.Point → ℝ) (D R τ p d a a₀ : ℝ) :
    fee φ β D R τ p d 0 0 0 a 0 0 0 0 0 a₀ 0 1 =
      Pecan.side φ D τ p d 0 0 0 a 0 0 0 + residual D a τ +
        (Peony.gain φ β + Offset.error 0 (p^6) (1/p) (Peony.chart φ β))/8 := by
  simp [fee,side,extra,drift,Lotus.loss,Lotus.lack,Lotus.factor,
    Cumin.loss,Cumin.cost,Cumin.rate,Aloe.side,Aloe.tail,Hyssop.error,
    Poppy.loss,Poppy.drift,Sage.slide,Cotton.small,residual]
  ring

theorem gain (φ : Momentum → ℝ) (β : Transfer.Point → ℝ) :
    Pecan.limit φ + Peony.gain φ β/8 = limit φ β := by
  unfold Pecan.limit Peony.gain limit
  ring

theorem fee_zero (hφ : Profile φ) (hβ : Transfer.Admissible β) (D R τ a a₀ : ℝ) :
    Tendsto (fun p => fee φ β D R τ p 0 0 0 0 a 0 0 0 0 0 a₀ 0 1)
      (𝓝[>] (0:ℝ)) (𝓝 (limit φ β + second D a τ)) := by
  have hg := Peony.error_zero (X:=fun _ : ℝ => 0)
    (l:=𝓝[>] (0:ℝ)) tendsto_const_nhds tendsto_id hφ hβ
  simp_rw [at_zero]
  have hh := ((Pecan.side_zero hφ D τ a).add_const (residual D a τ)).add
    ((hg.const_add (Peony.gain φ β)).div_const 8)
  rw [add_zero,show Pecan.limit φ + Pecan.second D τ + residual D a τ +
    Peony.gain φ β/8 = limit φ β + second D a τ by
      rw [←gain,second];ring] at hh
  exact hh

end Mallow
end Moat
