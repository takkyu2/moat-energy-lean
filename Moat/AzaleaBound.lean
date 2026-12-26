module

public import Moat.AzaleaContact
public import Moat.AzaleaHigh
public import Moat.AzaleaLow

/-! # A corrected kinetic test with a separate small loss for the low legs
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


theorem bound (hr : 1 < r) (ha : 0 ≤ a) (hσ : 0 < σ) (hd : 0 < d)
    (hl : Atlas.step L ≤ d) (he : 0 < e) (he' : e ≤ 1)
    (hf : ∀ k p, H k p ≠ 0 → p ∉ S) (hg : Off S G)
    (hk : ∀ k p q, G k p q ≠ 0 → σ^2 ≤ PairLog.sumSq k p q)
    (hm : ∀ k p, m k p ≠ 0 → k ∉ S ∧ p ∉ S)
    (hw : ∀ P q, V P q ≠ 0 → q ∉ S ∧ σ^2 ≤ Chords.height q^2)
    (hZ : Regular d B 6 Z) (hA : Regular d D 8 A) (hF : Regular d D₀ 8 F)
    (hz : build Z Y = pad H) (hu : build A U = bulk (PairLog.coefficient σ G))
    (ht : build F T = bulk (PairLog.coefficient σ (outgoing m V)))
    {Z₀ : Symbol L K} (h₀ : Regular d M₀ 8 Z₀)
    (ht₀ : build Z₀ T = bulk (PairLog.coefficient σ 𝓛)) (hψ : Fits .hard ψ) :
    |direct r H ψ + three r G ψ| ≤
      (√𝓑+√(small a r d M₀ T))*√(Truncated.cost a ψ) := by
  have hx (k p q : Site L) (hx : 𝓛 k p q ≠ 0) : σ^2 ≤ PairLog.sumSq k p q := by
    have hv : V (k+p) q ≠ 0 := fun h => hx (by simp [h,outgoing])
    exact (hw _ _ hv).2.trans
      (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [Azalea.split hψ r m V G,← add_assoc,add_mul]
  exact (abs_add_le ..).trans (add_le_add
    (high hr ha hσ hd hl he he' hf hg hk hm hw hZ hA hF hz hu ht ψ)
    (low hr ha hσ hd hx h₀ ht₀ ψ))

end Azalea
end Moat
