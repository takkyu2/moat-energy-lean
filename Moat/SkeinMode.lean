module

public import Moat.SkeinPhysical
public import Moat.PairLogModes
public import Moat.AegisFree
public import Moat.LocalParseval

/-! # The vacuum branch disappears on supported physical legs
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

theorem through (I : Type) [Fintype I] [Nonempty I] (hr : 1 < r) (S : Finset (Site L))
    (p : Site L) (ψ : Wave (Site L)) :
    remove (Aegis.main I r S) p (record I r ψ) =
      (high S p:ℂ) • record I r (mode p ψ) := by
  rw [remove_apply]
  have hh (x : Site L) : lower (Aegis.main I r S x) (record I r ψ) =
      Lens.synthesize (fun k => (high S k:ℂ) • record I r (mode k ψ)) x := by
    rw [main_lower I hr,Spectral.packet_apply]
    simp only [Lens.synthesize,map_sum,map_smul,smul_smul,mul_comm (plane _ _)]
  simp_rw [hh]
  exact Lens.inversion _ _

def Off (S : Finset (Site L)) (D : Site L → Site L → Site L → E) :=
  ∀ k p q, D k p q ≠ 0 → k ∉ S ∧ p ∉ S ∧ q ∉ S

theorem off_coeff (h : Off S D) (σ : ℝ) :
    Off S (PairLog.coefficient σ D) := by
  intro k p q hk
  by_contra hn
  have h₁ : D k p q = 0 := by_contra fun h₀ => hn (h _ _ _ h₀)
  have h₂ : D p q k = 0 := by
    by_contra h₀
    obtain ⟨ha,hb,hc⟩ := h _ _ _ h₀
    exact hn ⟨hc,ha,hb⟩
  have h₃ : D q k p = 0 := by
    by_contra h₀
    obtain ⟨ha,hb,hc⟩ := h _ _ _ h₀
    exact hn ⟨hb,hc,ha⟩
  exact hk (by simp [PairLog.coefficient,PairLog.triple,h₁,h₂,h₃])

theorem linear_mode (hr : 1 < r) (h : ∀ k p, F k p ≠ 0 → p ∉ S)
    (ψ : Wave (Site L)) (k p : Site L) :
    ⟪F k p,remove (Aegis.main I r S) p
      ((g (momentum k):ℂ) • record I r (mode k ψ))⟫_ℂ =
    ⟪F k p,(g (momentum k):ℂ) • record I r (mode p (mode k ψ))⟫_ℂ := by
  by_cases hj : F k p = 0
  · simp [hj]
  rw [map_smul,through I hr,high,if_neg (h _ _ hj),Complex.ofReal_one,one_smul]

theorem quadratic_mode (hr : 1 < r) (h : Off S D)
    (ψ : Wave (Site L)) (k p q : Site L) :
    ⟪D k p q,remove (Aegis.main I r S) q (remove (Aegis.main I r S) p
      ((g (momentum k):ℂ) • record I r (mode k ψ)))⟫_ℂ =
    ⟪D k p q,(g (momentum k):ℂ) • record I r (PairLog.legs ψ k p q)⟫_ℂ := by
  by_cases hj : D k p q = 0
  · simp [hj]
  have he := through I hr S
  have hp := (h k p q hj).2.1
  have hq := (h k p q hj).2.2
  simp only [map_smul,he,high,if_neg hp,if_neg hq,Complex.ofReal_one,one_smul,
    PairLog.legs]

end Skein
end Moat
