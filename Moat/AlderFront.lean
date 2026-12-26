module

public import Moat.AlderLocal
public import Moat.AegisRoving
public import Moat.StemModes

/-! # Contraction and alignment of the exchanged first record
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
local notation "𝕬" => applyTo 𝔸 𝔘
local notation "𝕭" => Sill.give d i₀ (groups P) (carry 𝔸 𝔙)
local notation "𝔛" => Aegis.base δ d s i₀ i₁ i₂ i₃ i₄ i₅ P e Q f₀ S h₀ hc
variable {ε : ℝ}

theorem contract (hd : 1 < d) (hc₀ : Colors i₀ i₁ i₂ i₃ i₄ i₅)
    (hf : Mirror.fee I d*(area f₀/volume L) ≤ c₀)
    (x : Site L) (v : Wave (Space I (Site L))) :
    ‖∑ o, 𝔘 o x v‖ ≤ ‖v‖ := by
  have ht := Aegis.separated hc₀.left hc₀.right hc₀.mi hc₀.ni δ a₀ d s P e Q S x
  rw [Aegis.front,view_sum]
  exact (Valve.contraction ht h₀ (start d i₃ f₀ hc x v)).trans
    (le_of_sq_le_sq (Record.seed_bound (seed_size hd hf i₃ x) hc v) (norm_nonneg _))

theorem primary (h : Clear i₀ i j l) : 𝕭 = 𝕬 := by
  rw [h.give,Aegis.front_eq]

theorem first (hd : 1 < d) (hc₀ : Colors i₀ i₁ i₂ i₃ i₄ i₅)
    (hf : Mirror.fee I d*(area f₀/volume L) ≤ c₀) (hi : i ≠ j) (hl : i ≠ l)
    (hδ : 0 < δ) (h₁ : 1 ≤ δ*L) (h : Clear i₀ i j l) (hP : Receiver.disjoint P) :
    (∀ o y, idle d (𝕭 o y)) ∧
    (∀ o y v, ‖𝕭 o y v‖ ≤ ‖v‖) ∧
    (∀ y, Ray.aligned (fun o => 𝕭 o y 𝒘)) ∧
    Skein.single δ 𝑯 (Stem.input d 𝕭 ψ) ≤ 2*𝑅 := by
  rw [primary h]
  have hi₁ (o : Bool) (y : Site L) : idle d (𝕬 o y) :=
    (send_idle d β b i j l W f g U ha i f y).comp
      ((idle_both δ d s i₀ i₁ i₂ i₃ i₄ i₅ P e Q f₀ S h₀ hc).1 o y)
  have hb (o : Bool) (y : Site L) (v : Wave (Space I (Site L))) : ‖𝕬 o y v‖ ≤ ‖v‖ :=
    (send_bound hi hl d β b W f g U ha y _).trans
      (Aegis.bounded hd hc₀ hP hf h₀ hc δ s e Q S o y v)
  refine ⟨hi₁,hb,fun y => Escort.aligned h hd hP β b W f g U ha 𝔛 y 𝒘,?_⟩
  have hu (o : Bool) : ∑ y, localMass (crop δ y 𝑯) (𝕬 o y 𝒘) ≤ 𝑅 := by
    have hh := Aegis.simple (b:=1) (T:=𝕬 o) (H:=𝑯) hδ h₁
      (fun y z => hi₁ o y _ (main_outside d S z))
      (fun y v => by rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (hb o y v) 2)
      zero_le_one 𝒘
    rwa [one_mul,main_local hd] at hh
  rw [Skein.single,sum_comm]
  exact (sum_le_sum fun o _ => hu o).trans_eq (by simp [nsmul_eq_mul])

theorem read (hd : 1 < d) (hc₀ : Colors i₀ i₁ i₂ i₃ i₄ i₅)
    (hf : Mirror.fee I d*(area f₀/volume L) ≤ c₀) (hi : i ≠ j) (hl : i ≠ l)
    (h : Clear i₀ i j l) (hw : 0 < (W.card:ℝ))
    (hf' : Mirror.fee I d*(area f/volume L) ≤ a) (hu : ‖ψ‖ = 1) :
    (Axial.readout d 𝕭 f f ψ-Axial.readout d 𝔘 f f ψ)^2 ≤
      (Spectral.mass ψ f+d*area f)*
        (a*volume L+β^2*Spectral.mass ψ g+b^2*∑ k, Spectral.mass ψ (U k)) := by
  rw [primary h]
  exact Escort.signal hd hw hi hl ha hf' β b g U hu
    (idle_both δ d s i₀ i₁ i₂ i₃ i₄ i₅ P e Q f₀ S h₀ hc).1
    (contract hd hc₀ hf)

end Alder
end Moat
