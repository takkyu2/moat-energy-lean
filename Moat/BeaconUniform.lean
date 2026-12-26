module

public import Moat.BeaconBuild

/-! # A first record with simultaneous uniform cost and signal up to arbitrary tolerance
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Beacon
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ascent Moat.Pane
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Cloud Moat.Axial Moat.Receiver Moat.Mirror
variable {x z H δ w m β u c b : ℝ} {N : ℕ} {ψ : Wave (Site L)} {Z : Finset (Site L)}
    {Q : Bool → J → Site L → ℝ} {e : Bool → Site L → ℝ}
    {θ : ℝ} {I : Type} [Fintype I] [Nonempty I] {i₀ i₁ i₂ i₃ : I}
theorem uniform (hd : 1 < d) (hp : Palette i₀ i₁ i₂ i₃)
    (hm : 0 < m) (hm' : m ≤ 1) (hc : 0 < C) (β : ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ A b : ℝ, 0 ≤ A → 0 ≤ b →
    ∀ᶠ z : ℝ in atTop, ∀ x, (p : Zone x z) → ∀ (L : ℕ) [NeZero L],
      ∀ (N : ℕ) (ψ : Wave (Site L)), State .hard N ψ → (N:ℝ) ≤ 2*x^4*volume L →
      kinetic ψ ≤ C^2*(x^10/z^2)*volume L → 1 ≤ Crest.depth H x z*L →
      ∀ (r u : ℝ), 0 < r → 28*r ≤ 1/4 → extent b*r ≤ 1/2 → 1 ≤ r*L →
      Crest.depth H x z ≤ u →
      ∀ {J : Type} [Fintype J] (Q : Bool → J → Site L → ℝ),
      Narrow (b*r) (bothAxes Q) → (∀ o k, ∑ j, (Q o j k)^2 ≤ A/2) →
      let θ := 10*Crest.angular δ x z
      let t := Crest.depth H x z
      let f := Axial.core (L:=L) θ t
      let U := clip (pieces L r) θ t
      let E := parts (pieces L r) (scarf θ t u β)
      let T := prime d x z i₀ i₁ i₂ i₃ U E Q f (pow_pos p.pos 4) (mul_pos hm (pow_pos p.pos 4))
      Mirror.fee I d * (area f/volume L) ≤ m*x^4 ∧
      4*x^4 * outlay x z U E Q ψ ≤ (1+2*m)*x^4*volume L + N ∧
      3*N ≤ 4*readout d T f f ψ + (1+23*m)*x^4*volume L := by
  filter_upwards [start_small C β hm,concentrated hc (slack_pos I hd hm)] with H hH ht
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [ht,eventually_mem_nhdsWithin,hi.eventually_lt_const zero_lt_one]
    with δ hδ h₀ h₁
  have hδ₀ : 0 < δ := h₀
  intro A b hA hb
  filter_upwards [Crest.valid hH.1 hδ₀ h₁.le,hδ,far_small b A hm]
    with z hv hmass hf x p L _ N ψ hψ hn hk htL r u hr hr' hu hl hu' J _ Q hq hQ
  obtain ⟨h₂,h₃,_⟩ := hv x p
  have hw := Crest.width_pos p hδ₀
  have h₄ := Crest.depth_pos p hH.1
  have ht₀ : Crest.depth H x z ≤ 1/4 := by nlinarith
  obtain ⟨_,ha,hg⟩ := hmass x p L htL
  exact build p hψ hn hk hd hp hm hm' hH.1 hH.2 hA (hf x p) hb hu hr hr' hl hq hQ
    (by positivity : 0 < 10*Crest.angular δ x z) (by linarith) ht₀ rfl hu' ha (hg N ψ hψ hn hk)

end Beacon
end Moat
