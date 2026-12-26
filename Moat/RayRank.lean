module

public import Moat.RayCreation

/-! # The first-channel functional as a sum of hard-core pair tests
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


def weighted (μ e h : Site L → ℝ) (k : Site L) :=
  e k * ∑ t, μ t * h (k+t)

def work (r : ℝ) (μ e f : Site L → ℝ) (H : J → Site L → ℝ)
    (A : J → Mirror.Test I L) (ψ : Wave (Site L)) :=
  ∑ i, bill (Spectral.atom ψ (tag r (A i))) (rank (weighted μ e (H i)) f)

def target (I : Type) [Fintype I] (r : ℝ) (e : Site L → ℝ)
    (ψ : Wave (Site L)) (k : Site L) := (e k:ℂ) • record I r (mode k ψ)

def line (r : ℝ) (T : Mirror.Test I L) (f : Site L → ℝ) (ψ : Wave (Site L)) (k x : Site L) :=
  (plane k x * ⟪T x (record I r ψ),record I r (lower (packet f x) (mode k ψ))⟫_ℂ).re

omit [Nonempty I] in
theorem rank_eq (r : ℝ) (T : Mirror.Test I L) (p f : Site L → ℝ) (ψ : Wave (Site L)) :
    bill (Spectral.atom ψ (tag r T)) (rank p f) =
      ∑ k, ∑ x, p k * line r T f ψ k x := by
  rw [bill_rank]
  simp only [tag,dyed,compress_inner,packet_apply p,map_sum,map_smul,inner_sum,inner_smul_right,
    mul_assoc,Complex.re_sum,Complex.re_ofReal_mul,line]
  rw [sum_comm]

theorem action (hr : 1 < r) (e f : Site L → ℝ) (H : J → Site L → ℝ)
    (A : J → Mirror.Test I L) (ψ : Wave (Site L)) (t k : Site L) :
    (⟪create r f H A ψ t k,target I r e ψ k⟫_ℂ).re =
      ∑ i, ∑ x, (e k * H i (k+t)) * line r (A i) f ψ k x := by
  rw [create,sum_inner,Complex.re_sum]
  conv => rhs;rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [target,raise_adj,map_smul,free_lower I hr,input,blend,smul_sum,sum_inner,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_left,inner_smul_left,starRingEnd_self_apply,Complex.conj_ofReal,
    inner_smul_right,line,←Complex.re_ofReal_mul,Complex.ofReal_mul]
  congr 1
  ring

theorem work_eq (hr : 1 < r) (μ e f : Site L → ℝ) (H : J → Site L → ℝ)
    (A : J → Mirror.Test I L) (ψ : Wave (Site L)) :
    work r μ e f H A ψ =
      ∑ t, μ t * ∑ k, (⟪create r f H A ψ t k,target I r e ψ k⟫_ℂ).re := by
  simp only [work,rank_eq,weighted,action hr,mul_sum,sum_mul]
  conv => lhs;arg 2;ext i;arg 2;ext k;rw [sum_comm]
  conv => lhs;arg 2;ext i;rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring

end Ray
end Moat
