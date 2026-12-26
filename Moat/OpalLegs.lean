module

public import Moat.OpalSymbol

/-! # Response and size bounds for both legs on the off-diagonal arc
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Opal
open Moat.Chords Moat.Shear Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k p P q : Site L}
    {w t r η θ α B a b x y u v d δ : ℝ}
local notation "𝑉" => volume L
local notation "𝒔" => Chords.s (L:=L)
local notation "𝒄" => Chords.c (L:=L)
local notation "𝒈" => Tariff.band (L:=L)


open Moat.Coral Moat.Fiber Moat.Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : Skein.Input L Bool E} {μ σ : Site L → ℝ} {H : Bool → Site L → ℝ}
local notation "𝑯" => Stem.mean μ (Tariff.low α B w)

theorem radii (hw : 0 < w) (hk : k ∈ band P w) (hP : δ*w ≤ gap P 0) :
    separated P k ∧ 1 ≤ rad w k ∧ rad w k ≤ 2 ∧ rad w k + δ/4 ≤ rad w (P-k) ∧
      gap P 0 ≤ 4*w*rad w (P-k) := by
  obtain ⟨h,h₁,h₂⟩ := (mem_filter.mp hk).2
  have hi := offsets h
  refine ⟨h,?_,?_,?_,?_⟩
  · rw [rad,le_div_iff₀ hw];linarith only [h₂]
  · rw [rad,div_le_iff₀ hw];linarith only [h₁]
  · apply le_of_mul_le_mul_left _ hw
    linarith only [hi,hP,unscale hw k,unscale hw (P-k)]
  linarith only [hi,h₂,hw,unscale hw (P-k)]

theorem first (z : Zone w η α B) (hm : Clouded μ η w)
    (hs : separated P k) (hx : 1 ≤ rad w k) (o : Bool) :
    |(-w)*𝑯 o k - resp (rate k o) (rad w k)| ≤ 600*η := by
  have hη := z.hη
  have hw := z.hw
  apply average z hs hm hx
  intro i
  rw [sub_self,abs_zero]
  have ht : 0 < rad w k := by linarith
  positivity

theorem second (z : Zone w η α B) (hm : Clouded μ η w)
    (hs : separated P k) (hp : 1 ≤ rad w (P-k)) (hu : gap P 0 ≤ 4*w*rad w (P-k))
    (o : Bool) :
    |(-w)*𝑯 o (P-k) - resp (rate k o) (rad w (P-k))| ≤ 600*η := by
  apply average z hs hm hp
  intro i
  have hh := slide i (P-k) (-k)
  rw [Coral.reverse] at hh
  have he : gap (P-k) (-k) ≤ 2*gap P 0 := by
    simpa only [zero_add,sub_eq_add_neg] using gap_shift P 0 (-k)
  linarith only [hh,he,hu,z.hη]

theorem near_unit (ha : 0 ≤ a) (ht : 1 ≤ t) (hη : η ≤ 1/10^10)
    (he : |b-resp a t| ≤ 600*η) : |b| ≤ 2 := by
  have hp : 0 < t := by linarith
  have hh := (small_resp ha hp).trans ((div_le_one hp).mpr ht)
  linarith only [he,hη,hh,abs_sub_abs_le_abs_sub b (resp a t)]

end Opal
end Moat
