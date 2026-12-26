module

public import Moat.OpalContrast
public import Moat.OpalLegs

/-! # Separating the two polarizations after averaging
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

theorem diff (z : Zone w η α B) (hm : Clouded μ η w)
    (hk : separated P k) (hx : 1 ≤ rad w k) :
    |(-w)*(𝑯 false k - 𝑯 true k) -
      contrast (rate k false) (rate k true) (rad w k)| ≤ 1200*η := by
  rw [contrast,mul_sub]
  have h₁ := abs_le.mp (Opal.first z hm hk hx false)
  have h₂ := abs_le.mp (Opal.first z hm hk hx true)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem primary (z : Zone w η α B) (hm : Clouded μ η w)
    (hk : k ∈ band P w) (hη : η ≤ 1/10^10) :
    1/1000 ≤ (-w)*(𝑯 false k-𝑯 true k) := by
  obtain ⟨hs,hx,hx',_,_⟩ := radii z.hw hk (δ:=0) (by rw [zero_mul];exact gap_nonneg ..)
  obtain ⟨hr,hh⟩ := rates hs
  linarith only [contrast_pos (hr false).1 (hr true).2 hh hx hx',
    (abs_le.mp (diff z hm hs hx)).1,hη]

theorem gain (z : Zone w η α B) (hm : Clouded μ η w) (hk : k ∈ band P w)
    (hd : 0 < δ) (hd' : δ ≤ 1) (he : 10^10*η ≤ δ) (hP : δ*w ≤ gap P 0) :
    δ/10^6 ≤ coeff w 𝑯 k (P-k) false - coeff w 𝑯 k (P-k) true ∧
      ∀ i, |coeff w 𝑯 k (P-k) i| ≤ 4 := by
  obtain ⟨hs,hx,hx',hp,hu⟩ := radii z.hw hk hP
  obtain ⟨hr,hh⟩ := rates hs
  have ht : 1 ≤ rad w (P-k) := by linarith only [hp,hx,hd]
  have hv : 0 ≤ rad w k/rad w (P-k) :=
    div_nonneg (by linarith only [hx]) (by linarith only [ht])
  have hv' : rad w k/rad w (P-k) ≤ 1 :=
    (div_le_one (by linarith only [ht])).mpr (by linarith only [hp,hd])
  have hq := second z hm hs ht hu
  constructor
  · have h₁ := abs_le.mp (diff z hm hs hx)
    have h₂ : (-w)*(𝑯 false (P-k)-𝑯 true (P-k)) ≤
        contrast (rate k false) (rate k true) (rad w (P-k))+1200*η := by
      unfold contrast
      linarith only [(abs_le.mp (hq false)).2,(abs_le.mp (hq true)).1]
    have h₃ := contrast_drop (hr false).1 (hr true).2 hh hx hx' hp hd hd'
    unfold coeff
    linarith only [h₁.1,mul_le_mul_of_nonneg_left h₂ hv,h₃,he,hd,
      mul_le_mul_of_nonneg_right hv' z.hη.le]
  intro i
  have hη : η ≤ 1/10^10 := by linarith only [he,hd']
  have hu₁ := near_unit (hr i).1 hx hη (Opal.first z hm hs hx i)
  have hu₂ := near_unit (hr i).1 ht hη (hq i)
  apply (abs_sub _ _).trans
  rw [abs_mul (rad w k/rad w (P-k)),abs_of_nonneg hv]
  linarith only [hu₁,hu₂,mul_le_of_le_one_left (abs_nonneg (-w*𝑯 i (P-k))) hv']

end Opal
end Moat
