module

public import Moat.AlderMoments
public import Moat.MyrtleInput

/-! # A uniform bound on the rear column before the spatial guard
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Myrtle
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


theorem column (hd : 1 < d) (hw : Admissible (8*r) W)
    (ht : 0 < t) (htr : t ≤ 8*r) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L)
    (hg : ∀ k, |g k| ≤ 1) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hβ : 0 < β) (hp : 𝑮 ≤ 1)
    (hi : i ≠ j) (hl : i ≠ l)
    (hz : Frame r Z) (hf : Mirror.fee I d*(area f₀/volume L) ≤ c₀)
    (x : Site L) (v : Wave (Space I (Site L))) :
    ∑ k, ‖𝑻 x k v‖^2 ≤ 4*(1/a₀*‖v‖^2) := by
  have hb (y : Site L) : ‖start d i₃ f₀ hc y v‖^2 ≤ ‖v‖^2 :=
    Record.seed_bound (seed_size hd hf i₃ y) hc v
  have ht₀ (y : Site L) : ∑ k, ‖𝔙 y k v‖^2 ≤ 1/a₀*‖v‖^2 := by
    unfold Aegis.rear sampler ready active
    simp only [LinearMap.comp_apply]
    exact (Receiver.limited _ _ h₀ _).trans (mul_le_mul_of_nonneg_left (hb y) (by positivity))
  let A : Unit → Op I (Site L) := fun _ => LinearMap.id
  have ht₁ (y : Site L) :
      (‖brick Z x y‖^4)^2*(∑ k, ∑ e, ‖A e (𝔙 y k v)‖^2) ≤ 1/a₀*‖v‖^2 := by
    simp only [A,Fintype.sum_unique,LinearMap.id_apply]
    refine le_trans ?_ (ht₀ y)
    exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
      (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) (brick_le hz.pos ..)))
  simpa only [A,Fintype.sum_unique,LinearMap.id_apply] using
    Alder.local_bound (ha:=ha) (b:=b) (f:=f) (U:=U) (V:=𝔙) hd hw ht htr ht' hL hg he hβ hp hi hl hz
      A (fun _ _ _ _ => rfl) x q v ht₁

theorem single_le {J : Type} [Fintype J] {T : Site L → J → Op I (Site L)}
    (ha : 0 < a) (hd : 1 < d) (ht : ∀ y j, idle d (T y j))
    (hc : ∀ y (v : Wave (Space I (Site L))), ∑ j, ‖T y j v‖^2 ≤ 4*(1/a*‖v‖^2))
    (h : 0 < δ) (hl : 1 ≤ δ*L) (S : Finset (Site L)) (ψ : Wave (Site L)) :
    Skein.single δ (main I d S) (Flux.incoming d T ψ) ≤ 4*(1/a*((102*δ*L)^2*Spectral.occ ψ (univ \ S))) := by
  have hh := average h hl (main I d S) (record I d ψ)
  rw [main_local hd] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity)) (by norm_num))
  simp only [Skein.single,Flux.incoming,localMass,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  simp only [Alder.idle_crop d δ S y z _ (ht y _) _]
  exact hc y _

end Myrtle
end Moat
