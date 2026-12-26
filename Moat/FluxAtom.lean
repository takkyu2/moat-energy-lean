module

public import Moat.FluxSource

/-! # Restoring the innermost annihilation before grouping by total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Flux

open Moat.Chords Moat.Mirror
variable {L : ℕ} [NeZero L] {I J H E : Type} [Fintype I] [Fintype J] [Fintype H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {k q v P : Site L} {r t w u a b e δ σ α d B D : ℝ}
  {W : Site L → J × H → ℝ} {Q : J → H → Site L → ℝ}
  {M : Site L → Site L → J → ℝ} {T : Skein.Input L J E} {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L

variable [Nonempty I]

theorem leg3 (r : ℝ) (f : Site L → ℝ) (ψ : Wave (Site L)) (k q v : Site L)
    (u : Wave (Space I (Site L))) :
    (⟪u,Conduit.leg3 r I ψ f k q v⟫_ℂ).re =
      f v*(⟪u,record I r (PairLog.legs ψ k q v)⟫_ℂ).re /𝑉 := by
  have hh : (f v:ℂ)/(L:ℂ)^2 = ((f v/𝑉:ℝ):ℂ) := by simp [volume]
  rw [Conduit.leg3,hh,inner_smul_right,Complex.re_ofReal_mul,div_mul_eq_mul_div]
  rfl

theorem atom (hr : 1 < r) (i : I) (Q : J → H → Site L → ℝ)
    (V : Site L → J → Op I (Site L)) (ψ : Wave (Site L))
    (k q : Site L) (j : J) (h : H) :
    Spectral.atom ψ (tag r (fun y => Relay.privateList r i Q V y (j,h))) k q =
      ∑ v, Q j h v *
        (⟪modes (incoming r V ψ) (k+q+v) j,record I r (PairLog.legs ψ k q v)⟫_ℂ).re /𝑉 := by
  rw [Mirror.pair]
  simp only [Relay.privateList,LinearMap.comp_apply,raise_adj,private_lower hr,
    Conduit.triple,inner_sum,Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [←leg3]
  simp only [modes,incoming,fourier,sum_inner,inner_smul_left,inner_smul_right,
    starRingEnd_self_apply,Complex.re_sum]

theorem line (hr : 1 < r) (i : I) (W : Site L → J × H → ℝ)
    (Q : J → H → Site L → ℝ) (V : Site L → J → Op I (Site L))
    (m : Site L → Site L → ℝ) (ψ : Wave (Site L)) (k q : Site L) :
    m k q*Orbit.line r W (Relay.privateList r i Q V) ψ k q =
      (∑ v, (⟪outgoing m (source (collapse W Q) (incoming r V ψ)) k q v,
        record I r (PairLog.legs ψ k q v)⟫_ℂ).re) /𝑉 := by
  simp only [Orbit.line,Fintype.sum_prod_type (α₁:=J),atom hr,read]
  simp only [mul_sum,←mul_div_assoc,←sum_div]
  congr 1
  conv => rhs; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem score (hr : 1 < r) (i : I) (W : Site L → J × H → ℝ)
    (Q : J → H → Site L → ℝ) (V : Site L → J → Op I (Site L))
    (m : Site L → Site L → ℝ) (ψ : Wave (Site L)) :
    Orbit.test r W (Relay.privateList r i Q V) m ψ =
      Skein.three r (outgoing m (source (collapse W Q) (incoming r V ψ))) ψ := by
  simp only [Orbit.test,line hr,Skein.three,PairLog.pairing,PairLog.total,←sum_div]

end Flux
end Moat
