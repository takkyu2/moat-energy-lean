module

public import Moat.AzaleaCombine

/-! # Preserving the full high-mode interference with the original channel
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


variable [Nonempty I] {S : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑿" => Wave (Space I (Site L))
local notation "𝑯" => Aegis.main I r S
local notation "𝑯₀" => Aegis.main I r (∅ : Finset (Site L))
variable {T : Input L K (Wave (Space I (Site L)))}
    {G : Site L → Site L → Site L → Wave (Space I (Site L))}

variable {P : Type} [Fintype P] {D₀ M₀ : ℝ}
    {Y : Input L P (Wave (Space I (Site L)))}
    {U : Input L J (Wave (Space I (Site L)))}
    {Z : Symbol L P} {H : Site L → Site L → Wave (Space I (Site L))}
    {V : Site L → Site L → Wave (Space I (Site L))}
    {m : Site L → Site L → ℝ}
local notation "𝔾" => (G+outgoing m V)
local notation "𝑴" => (fun k p => 1-m k p)
local notation "𝓛" => outgoing 𝑴 V
local notation "𝓑" => (r*directPrice a H + r^2*PairLog.weighted a σ 𝔾 +
  lossFactor a*remainder r e d B (D+D₀) 𝑯 Y (Azalea.append U T))


theorem high (hr : 1 < r) (ha : 0 ≤ a) (hσ : 0 < σ) (hd : 0 < d)
    (hl : Atlas.step L ≤ d) (he : 0 < e) (he' : e ≤ 1)
    (hf : ∀ k p, H k p ≠ 0 → p ∉ S) (hg : Off S G)
    (hk : ∀ k p q, G k p q ≠ 0 → σ^2 ≤ PairLog.sumSq k p q)
    (hm : ∀ k p, m k p ≠ 0 → k ∉ S ∧ p ∉ S)
    (hw : ∀ P q, V P q ≠ 0 → q ∉ S ∧ σ^2 ≤ Chords.height q^2)
    (hZ : Regular d B 6 Z) (hA : Regular d D 8 A) (hF : Regular d D₀ 8 F)
    (hz : build Z Y = pad H) (hu : build A U = bulk (PairLog.coefficient σ G))
    (ht : build F T = bulk (PairLog.coefficient σ (outgoing m V))) (ψ : Wave (Site L)) :
    |direct r H ψ + three r 𝔾 ψ| ≤ √𝓑*√(Truncated.cost a ψ) := by
  have hx (k p q : Site L) (hx : 𝔾 k p q ≠ 0) :
      (k ∉ S ∧ p ∉ S ∧ q ∉ S) ∧ σ^2 ≤ PairLog.sumSq k p q := by
    by_cases hh : G k p q = 0
    · have hv : V (k+p) q ≠ 0 := fun h => hx (by simp [hh,h,outgoing])
      have hm' := hm k p (fun h => hx (by simp [hh,h,outgoing]))
      exact ⟨⟨hm'.1,hm'.2,(hw _ _ hv).1⟩,(hw _ _ hv).2.trans
        (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))⟩
    exact ⟨hg _ _ _ hh,hk _ _ _ hh⟩
  have hb : build (Azalea.append A F) (Azalea.append U T) =
      bulk (PairLog.coefficient σ 𝔾) := by rw [build_append,hu,ht,add_bulk]
  exact (Skein.kinetic ha hr hσ hf (fun _ _ _ h => (hx _ _ _ h).1)
    (fun _ _ _ h => (hx _ _ _ h).2) ψ).trans (mul_le_mul_of_nonneg_right
      (sqrt_le_sqrt (Skein.bill (Aegis.main_gram I hr S) hr.le ha hd hl he he' hZ
        (regular hA hF) hz hb)) (sqrt_nonneg _))

end Azalea
end Moat
