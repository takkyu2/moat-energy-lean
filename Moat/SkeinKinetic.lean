module

public import Moat.SkeinMode
public import Moat.PairLogDual

/-! # Joint physical Cauchy bound for one return and the three-leg return
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Skein

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

open Moat.Mirror Moat.Aegis
variable [Nonempty I] {S : Finset (Site L)} {σ r : ℝ} {ψ : Wave (Site L)}
local notation "𝑉" => volume L
variable {F : Site L → Site L → Wave (Space I (Site L))}
    {D : Site L → Site L → Site L → Wave (Space I (Site L))}

def direct (r : ℝ) (F : Site L → Site L → Wave (Space I (Site L))) (ψ : Wave (Site L)) :=
  ∑ k, ∑ p, (⟪F k p,(g (momentum k):ℂ) • record I r (mode p (mode k ψ))⟫_ℂ).re

def three (r : ℝ) (D : Site L → Site L → Site L → Wave (Space I (Site L))) (ψ : Wave (Site L)) :=
  PairLog.pairing D (fun k p q => record I r (PairLog.legs ψ k p q)) / 𝑉

theorem realize (hr : 1 < r) (hσ : 0 < σ)
    (hf : ∀ k p, F k p ≠ 0 → p ∉ S) (h : Off S D)
    (hs : ∀ k p q, D k p q ≠ 0 → σ^2 ≤ PairLog.sumSq k p q) (ψ : Wave (Site L)) :
    (∑ k, (⟪combined (Aegis.main I r S) F (PairLog.coefficient σ D) k,
      (g (momentum k):ℂ) • record I r (mode k ψ)⟫_ℂ).re) =
      direct r F ψ + three r D ψ := by
  simp only [mode_value,linear_mode hr hf,quadratic_mode hr (off_coeff h σ),sum_add_distrib]
  refine congrArg (fun x => direct r F ψ+x) ?_
  rw [three,eq_div_iff (volume_pos L).ne',mul_comm]
  exact PairLog.return_exact (G:=fun k p q => record I r (PairLog.legs ψ k p q))
    (fun k p q => congrArg (record I r) (PairLog.legs_rotate ψ k p q)) hs hσ

theorem kinetic (ha : 0 ≤ a) (hr : 1 < r) (hσ : 0 < σ)
    (hf : ∀ k p, F k p ≠ 0 → p ∉ S) (h : Off S D)
    (hs : ∀ k p q, D k p q ≠ 0 → σ^2 ≤ PairLog.sumSq k p q) (ψ : Wave (Site L)) :
    |direct r F ψ + three r D ψ| ≤
      √(PairLog.expense a (combined (Aegis.main I r S) F (PairLog.coefficient σ D))) *
        √(Truncated.cost a ψ) := by
  rw [←realize hr hσ hf h hs]
  refine (PairLog.dual_bound ha _ (fun k => record I r (mode k ψ))).trans_eq ?_
  simp only [preserve I hr,Truncated.cost]

end Skein
end Moat
