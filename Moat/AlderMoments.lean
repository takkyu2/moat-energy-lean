module

public import Moat.AlderLocal
public import Moat.FluxSource

/-! # Control both local moments of the combined rear list by a single depleted mass
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Alder
open Moat.Chords Moat.Spectral Moat.Pane Moat.Cloud Moat.Receiver Moat.Mirror
open Moat.LocalTest Moat.Aperture Moat.Across Moat.Guard Moat.Escort
variable {L : ℕ} [NeZero L] {Z W S : Finset (Site L)}
    {I J K E H : Type} [Fintype I] [Nonempty I] [Fintype J] [Fintype K] [Fintype E] [Fintype H]
    {V : Site L → Bool × K → Op I (Site L)}
    {f g : Site L → ℝ} {U : J → Site L → ℝ} {i j l n : I}
    {a b d β t r B : ℝ} {ha : 0 < a}
local notation "𝔸" => send d β b i j l W f g U ha i f
local notation "𝔹" => send d β b i j l W f g U ha j g
local notation "𝛘" => Roving.pad Z W r
local notation "𝑮" => Escort.price I d r t a β

open Moat.Aegis
variable {δ s a₀ c₀ b₀ : ℝ} {h₀ : 0 < a₀} {hc : 0 < c₀} {ψ : Wave (Site L)}
    {i₀ i₁ i₂ i₃ i₄ i₅ : I} {P : Bool × K → Site L → ℝ} {e : E → Site L → ℝ}
    {Q : Bool → H → Site L → ℝ} {f₀ : Site L → ℝ} {q : K → Site L}
local notation "𝑯" => main I d S
local notation "𝒘" => record I d ψ
local notation "𝑅" => ((102*δ*L)^2*Spectral.occ ψ (univ \ S))
local notation "𝔘" => Aegis.front δ d s i₀ i₁ i₂ i₃ i₄ i₅ P e Q f₀ S h₀ hc
local notation "𝔙" => Aegis.rear δ d s i₀ i₁ i₂ i₃ i₄ i₅ P e Q f₀ S h₀ hc
local notation "𝑻" => combine 𝔸 𝔹 𝛘 q 𝔙
local notation "𝛬" => ((2+2*(Mirror.fee I d/2)^2)/a₀)

omit [Nonempty I] in
theorem idle_crop (d δ : ℝ) (S : Finset (Site L)) (x z : Site L)
    (T : Op I (Site L)) (h : idle d T) (w : Wave (Space I (Site L))) :
    lower (crop δ x (main I d S) z) (T w) = T (lower (crop δ x (main I d S) z) w) := by
  rw [lower_crop,h _ (main_outside d S z),lower_crop,map_smul]

theorem moments (hd : 1 < d) (hw : Admissible (8*r) W)
    (ht : 0 < t) (htr : t ≤ 8*r) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L)
    (hg : ∀ k, |g k| ≤ 1) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hβ : 0 < β) (hp : 𝑮 ≤ 1)
    (hi : i ≠ j) (hl : i ≠ l)
    (hz : Frame r Z) (hδ : 0 < δ) (hZ : 128/(r*L) ≤ δ) (h₁ : 1 ≤ δ*L)
    (hc₀ : Colors i₀ i₁ i₂ i₃ i₄ i₅) (hf : Mirror.fee I d*(area f₀/volume L) ≤ c₀) :
    Skein.single δ 𝑯 (Flux.incoming d 𝑻 ψ) ≤ 1/a₀*(64*𝑅) ∧
    Skein.pair δ 𝑯 (Flux.incoming d 𝑻 ψ) ≤ 𝛬*(64*𝑅) := by
  have hV := rear_shift hd hc₀ hf hδ hz hZ h₀ hc s P e Q S ψ
  have hh := Aegis.average hδ h₁ 𝑯 𝒘
  rw [main_local hd] at hh
  constructor
  · calc
      _ ≤ ∑ x, 4*(1/a₀*localMass (crop δ x 𝑯) 𝒘) := by
        refine sum_le_sum fun x _ => ?_
        exact local_bound (ha:=ha) (b:=b) (f:=f) (U:=U) (V:=𝔙) hd hw ht htr ht' hL hg he hβ hp hi hl hz
          (fun z => lower (crop δ x 𝑯 z)) (idle_crop d δ S x) x q 𝒘 (fun y => (hV x y).1)
      _ ≤ _ := by
        rw [←mul_sum,←mul_sum]
        have hu : 0 ≤ 𝑅 := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans hh
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1/a₀))
          (by norm_num : (0:ℝ) ≤ 4)).trans (by nlinarith only [show 0 ≤ 1/a₀*𝑅 by positivity])
  calc
    _ ≤ ∑ x, 4*(16*(𝛬*localMass (crop δ x 𝑯) 𝒘)) := by
      refine sum_le_sum fun x _ => ?_
      have hA (z : Site L × Site L) (T : Op I (Site L)) (ht : idle d T)
          (w : Wave (Space I (Site L))) :
          (lower (crop δ x 𝑯 z.2) ∘ₗ lower (crop δ x 𝑯 z.1)) (T w) =
            T ((lower (crop δ x 𝑯 z.2) ∘ₗ lower (crop δ x 𝑯 z.1)) w) := by
        rw [LinearMap.comp_apply,idle_crop _ _ _ _ _ T ht,idle_crop _ _ _ _ _ T ht]
        rfl
      have hB := local_bound (ha:=ha) (b:=b) (f:=f) (U:=U) (V:=𝔙)
        (B:=16*(𝛬*localMass (crop δ x 𝑯) 𝒘)) hd hw ht htr ht' hL hg he hβ hp hi hl hz
        (fun z : Site L × Site L => lower (crop δ x 𝑯 z.2) ∘ₗ lower (crop δ x 𝑯 z.1))
        hA x q 𝒘 (fun y => by
          simpa only [Guard.twice,Fintype.sum_prod_type,LinearMap.comp_apply] using (hV x y).2)
      simpa only [Flux.incoming,Guard.twice,Fintype.sum_prod_type,LinearMap.comp_apply] using hB
    _ ≤ _ := by
      rw [←mul_sum,←mul_sum,←mul_sum]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 𝛬))
        (by norm_num : (0:ℝ) ≤ 16)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

end Alder
end Moat
