module

public import Moat.FluxKernel
public import Moat.FluxReturn
public import Moat.FluxAtom
public import Moat.StemCost
public import Moat.StemSignal

/-! # Energy duality for the direct and returned pair sources, with one common square root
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

variable [Nonempty I] {S : Finset (Site L)} {K : Type} [Fintype K]
    {H₀ : K → Site L → ℝ} {U : K → Mirror.Test I L} {V : Site L → J → Op I (Site L)}
    {χ f μ : Site L → ℝ} {ψ : Wave (Site L)} {i : I}
    {A c h β ρ C : ℝ}
local notation "𝕋" => incoming r V ψ
local notation "𝕄" => collapse W Q
local notation "𝔻" => outgoing m (source (collapse W Q) (incoming r V ψ))
local notation "𝕊" => Stem.input r U ψ
local notation "𝔽" => Stem.front χ f (Stem.mean μ H₀) (Stem.input r U ψ)

omit [Nonempty I] in
theorem cut (ht : ∀ k p q j h, m k p ≠ 0 → W (k+p) (j,h) ≠ 0 → Q j h q ≠ 0 →
    σ^2 ≤ PairLog.sumSq k p q) (T : Skein.Input L J E) (k p q : Site L)
    (hq : outgoing m (source (collapse W Q) T) k p q ≠ 0) : σ^2 ≤ PairLog.sumSq k p q := by
  have hh : source (collapse W Q) T (k+p) q ≠ 0 := fun he => hq (by simp [outgoing,he])
  obtain ⟨j,h,hj,hh'⟩ := witness hh
  exact ht k p q j h (fun he => hq (by simp [outgoing,he])) hj hh'

def defect (a r e d B D : ℝ) (S : Finset (Site L))
    (U : K → Mirror.Test I L) (V : Site L → J → Op I (Site L)) (ψ : Wave (Site L)) :=
  Skein.lossFactor a * Skein.remainder r e d B D (Aegis.main I r S)
    (Stem.input r U ψ) (incoming r V ψ)

theorem dual (hr : 1 < r) (ha : 0 ≤ a) (hσ : 0 < σ) (i : I)
    (hd : 0 < d) (hl : Atlas.step L ≤ d) (he : 0 < h) (he' : h ≤ 1)
    (hf : ∀ p, f p ≠ 0 → p ∉ S)
    (hq : ∀ P v j h, W P (j,h) ≠ 0 → Q j h v ≠ 0 → v ∉ S)
    (hm : ∀ k q, m k q ≠ 0 → k ∉ S ∧ q ∉ S)
    (ht : ∀ k p q j h, m k p ≠ 0 → W (k+p) (j,h) ≠ 0 → Q j h q ≠ 0 →
      σ^2 ≤ PairLog.sumSq k p q)
    (hA : Skein.Regular d B 6 (Stem.table χ f (Stem.mean μ H₀)))
    (hC : Skein.Regular d D 8 (matrix σ m 𝕄))
    (h₁ : Skein.directPrice a 𝔽 ≤ A) (h₂ : PairLog.weighted a σ 𝔻 ≤ C) :
    |Sieve.near χ r μ (fun k => g (momentum k)*f k) f H₀ U ψ +
      Orbit.test r W (Relay.privateList r i Q V) m ψ| ≤
      √(r*A + r^2*C + defect a r h d B D S U V ψ) * √(Truncated.cost a ψ) := by
  rw [←Stem.direct,score hr]
  have hx := Skein.bill (Aegis.main_gram I hr S) hr.le ha hd hl he he' hA hC
    (Stem.built χ f (Stem.mean μ H₀) 𝕊) (built σ m 𝕄 𝕋)
  refine (Skein.kinetic ha hr hσ (Stem.off hf χ (Stem.mean μ H₀) 𝕊)
    (inactive hq hm 𝕋) (cut ht 𝕋) ψ).trans ?_
  refine mul_le_mul_of_nonneg_right (sqrt_le_sqrt (hx.trans ?_)) (sqrt_nonneg _)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (by linarith only [hr]))
    (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))) le_rfl

end Flux
end Moat
