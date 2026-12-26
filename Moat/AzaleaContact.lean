module

public import Moat.FluxDual
public import Moat.PairKernel

/-! # The exact null direction from a fixed sum of annihilated momenta
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Azalea
open Moat.Mirror Moat.Flux Moat.Skein
variable {L : ℕ} [NeZero L] {I J K X E : Type} [Fintype I] [Fintype J] [Fintype K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d B C D a r σ e b : ℝ} {n : ℕ}
    {A : Symbol L J} {F : Symbol L K}
local notation "𝑽" => volume L


theorem vanish {ψ : Wave (Site L)} (h : Fits .hard ψ) (P : Site L) :
    ∑ k, mode (P-k) (mode k ψ) = 0 := by
  have hz (q : Site L) : plane q 0 = (L:ℂ)⁻¹ := by
    rw [plane,phase_comm,Skein.zero_phase,one_div]
  have he (k q : Site L) : k+q = P ↔ q = P-k := by
    rw [add_comm,eq_sub_iff_add_eq]
  have hh := Spectral.kill_multiplier h (fun q => if q=P then (1:ℂ) else 0) 0
  simp only [Spectral.leg,hz,he,ite_smul,one_smul,zero_smul,Fintype.sum_ite_eq',
    ← smul_sum] at hh
  have hn : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  exact (smul_eq_zero.mp hh).resolve_left (mul_ne_zero (inv_ne_zero hn) (inv_ne_zero hn))

variable {ψ : Wave (Site L)}
local notation "𝑿" => Wave (Space I (Site L))

theorem contact (h : Fits .hard ψ) (r : ℝ) (U : Site L → Site L → 𝑿) :
    three r (outgoing (fun _ _ => 1) U) ψ = 0 := by
  rw [three,PairLog.pairing,PairLog.regroup]
  have he (k P : Site L) : k+(P-k) = P := by abel
  simp only [outgoing,he,Complex.ofReal_one,one_smul,PairLog.legs,← Complex.re_sum,← inner_sum,
    ← map_sum,vanish h,map_zero,inner_zero_right,Complex.zero_re,sum_const_zero,zero_div]

theorem split (h : Fits .hard ψ) (r : ℝ) (m : Site L → Site L → ℝ)
    (U : Site L → Site L → 𝑿) (D : Site L → Site L → Site L → 𝑿) :
    three r D ψ = three r (D + outgoing m U) ψ +
      three r (outgoing (fun k p => 1-m k p) U) ψ := by
  have he : three r (D + outgoing m U) ψ +
      three r (outgoing (fun k p => 1-m k p) U) ψ =
      three r D ψ + three r (outgoing (fun _ _ => 1) U) ψ := by
    simp only [three,PairLog.pairing,PairLog.total,Pi.add_apply,outgoing,Complex.ofReal_sub,
      sub_smul,inner_sub_left,inner_add_left,Complex.add_re,Complex.sub_re,sum_add_distrib,
      sum_sub_distrib,add_div,sub_div]
    ring
  rw [he,contact h,add_zero]

end Azalea
end Moat
