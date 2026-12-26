module

public import Moat.FluxRows
public import Moat.FluxDual

/-! # Sharp joint physical bound from coarse transverse sheets and weighted radial sums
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

open Moat.Compass
local notation "𝜂" => (e*α/10^9)

theorem joint (hr : 1 < r) (ha : 0 ≤ a) (hσ : 0 < σ) (i : I)
    (hd : 0 < d) (hl : Atlas.step L ≤ d) (hh : 0 < h) (hh' : h ≤ 1)
    (hf : ∀ p, f p ≠ 0 → p ∉ S)
    (hq : ∀ P v j h, W P (j,h) ≠ 0 → Q j h v ≠ 0 → v ∉ S)
    (hm : ∀ k q, m k q ≠ 0 → k ∉ S ∧ q ∉ S)
    (ht : ∀ k p q j h, m k p ≠ 0 → W (k+p) (j,h) ≠ 0 → Q j h q ≠ 0 →
      σ^2 ≤ PairLog.sumSq k p q)
    (hA : Skein.Regular d B 6 (Stem.table χ f (Stem.mean μ H₀)))
    (hC : Skein.Regular d D 8 (matrix σ m 𝕄))
    (hχ : ∀ p, |χ p| ≤ 1) (hf' : ∀ p, |f p| ≤ 1)
    (hc : ∀ k, f k ≠ 0 → height k ≤ c) (hp : ∀ t, 0 ≤ μ t) (hμ : ∑ t, μ t = 1)
    (hu : ∀ x, Ray.aligned (fun i => U i x (record I r ψ)))
    (hH : ∀ i, Spectral.area (H₀ i) ≤ β)
    (hσ' : σ ≤ 1) (hw : 0 < w) (hw' : w ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1) (he₀ : e*log (1/w) ≤ 1)
    (hs : Atlas.step L ≤ e*σ) (hm' : 1 ≤ σ*L) (hL : 1 ≤ w*L)
    (hα' : α ≤ 1) (hA' : 0 ≤ A)
    (s : Compass.Grid L α 𝜂 t ρ σ)
    (hW : Sheets α 𝜂 t A W) (hQ : Reads α 𝜂 t b W Q) (hb : b+𝜂 ≤ α)
    (ht' : ∀ j h v, Q j h v ≠ 0 → 10^16*PairLog.radius σ v ≤ α^2)
    (hz : ∀ j, tally (charge a σ w α) Q j ≤ C)
    (hz' : ∀ k q, |m k q| ≤ 1) :
    |Sieve.near χ r μ (fun k => g (momentum k)*f k) f H₀ U ψ +
      Orbit.test r W (Relay.privateList r i Q V) m ψ| ≤
      √(r*((1+a*c^2)/𝑉 * (β*Ray.quota r U ψ)) +
        r^2*((2/𝑉)*(((1+e)*A)*(C*Relay.energy r V ψ))) +
        defect a r h d B D S U V ψ) * √(Truncated.cost a ψ) :=
  dual hr ha hσ i hd hl hh hh' hf hq hm ht hA hC
    (Stem.direct_bound ha hχ hf' hc hp hμ hu hH)
    (rows hσ hσ' hw hw' he he' he₀ hs hm' hL hα' ha hA' s hW hQ hb ht' hz hz' 𝕋)

end Flux
end Moat
