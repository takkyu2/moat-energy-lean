module

public import Moat.FacetConcentration
public import Moat.LindenBalance

/-! # Recovering a narrower tip occupation from the power bound
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Juniper
open Moat.Chords Moat.Across Moat.Spectral Moat.Side Moat.Aperture
variable {L N j : ℕ} [NeZero L] {ψ : Wave (Site L)}
    {x r s δ d h t A w ν κ J ξ θ α : ℝ}
local notation "𝑉" => volume L
local notation "𝑆" => edges L (16*δ^2) h

set_option exponentiation.threshold 6000

theorem shrink (ψ : Wave (Site L)) (N : ℕ) (ht : 0 < h) (s : ℝ) :
    escaped ψ N δ h ≤ escaped ψ N δ s + kinetic ψ / h^2 := by
  let U := edges L (16*δ^2) s
  have hh := occ_tail ψ ht (S:=U \ 𝑆) (by
    intro k hk h₁
    obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hk
    apply hn
    rcases mem_union.mp hu with he|he
    · exact mem_union_left _ (mem_filter.mpr ⟨h₁,(mem_filter.mp he).2⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h₁,(mem_filter.mp he).2⟩))
  have he : occ ψ (U \ 𝑆) + occ ψ (U ∩ 𝑆) = occ ψ U := by
    unfold occ
    rw [show U \ 𝑆 = U \ (U ∩ 𝑆) by ext k; simp only [Finset.mem_sdiff,mem_inter];tauto]
    exact sum_sdiff inter_subset_left
  have he' := occ_mono ψ (show U ∩ 𝑆 ⊆ 𝑆 from inter_subset_right)
  unfold escaped
  change (N:ℝ)-occ ψ 𝑆 ≤ (N:ℝ)-occ ψ U+_
  linarith only [hh,he,he']

theorem narrow (hψ : State .hard N ψ) (ht : 0 < h)
    (hx : 0 < x) (hx' : x ≤ 1/10^100) (hL : 10^11 ≤ x^1198*L)
    (hN : (N:ℝ) ≤ 2*x^1600*𝑉) (hE : kinetic ψ ≤ x^4000*𝑉) :
    escaped ψ N (x^404) h ≤ (x^1601+x^4000/h^2)*𝑉 := by
  have ha := Facet.power_concentration hψ hx hx' hL hN hE
  have hb : escaped ψ N (x^404) (x^1198) ≤ x^1601*𝑉 :=
    sub_le_iff_le_add'.mpr ha
  exact (shrink (δ:=x^404) ψ N ht (x^1198)).trans
    ((add_le_add hb (div_le_div_of_nonneg_right hE (sq_nonneg _))).trans_eq (by ring))

theorem spins (hψ : State .hard N ψ) (ht : 0 < h)
    (hx : 0 < x) (hx' : x ≤ 1/10^100) (hL : 10^11 ≤ x^1198*L)
    (hN : (N:ℝ) ≤ 2*x^1600*𝑉) (hE : kinetic ψ ≤ x^4000*𝑉) (o : Bool) :
    escaped (Canopy.look o ψ) N (x^404) h ≤ (x^1601+x^4000/h^2)*𝑉 :=
  narrow (Canopy.state hψ o) ht hx hx' hL hN ((Canopy.energy ψ o).trans_le hE)

end Juniper
end Moat
