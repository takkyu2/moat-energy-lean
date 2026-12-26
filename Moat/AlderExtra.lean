module

public import Moat.AlderFront
public import Moat.SapTests

/-! # Smallness of the remaining test after exchange, with separate probe and main channel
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
variable {F : Bool → K → Site L → ℝ}
local notation "𝚷" => Sill.give d i₁ F 𝔙
local notation "𝕿" => Sap.full d i₀ i₁ P F 𝔙
local notation "𝕾" => Sap.rest d i₀ i₁ P F 𝛘 (carry 𝔸 𝔙) (carry 𝔹 𝔙)

omit [Nonempty I] in
theorem whole (h : Clear i₀ i j l) (h' : Clear i₁ i j l) :
    Sap.full d i₀ i₁ P F (carry 𝔹 𝔙) = applyTo 𝔹 𝕿 := by
  rw [Sap.full,Sap.full,h.give,h'.give]
  funext o y
  apply LinearMap.ext
  intro v
  simp only [applyTo,Pi.add_apply,LinearMap.add_apply,LinearMap.comp_apply,map_add]

theorem extra (hd : 1 < d) (hw : Admissible (8*r) W)
    (ht : 0 < t) (htr : t ≤ 8*r) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L)
    (hg : ∀ k, |g k| ≤ 1) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hβ : 0 < β) (hp : 𝑮 ≤ ε^2) (hε : 0 < ε)
    (hi : i ≠ j) (hl : i ≠ l)
    (hz : Frame r Z) (hε' : ε ≤ 1) (h : Clear i₀ i j l) (h' : Clear i₁ i j l)
    (hc₀ : Colors i₀ i₁ i₂ i₃ i₄ i₅) (hf : Mirror.fee I d*(area f₀/volume L) ≤ c₀)
    (hP : Receiver.disjoint P) (hu : ∀ o y, idle d (𝚷 o y))
    (hv : ∀ o y v, ‖𝚷 o y v‖^2 ≤ ε^2*‖v‖^2) :
    (∀ o y, idle d (𝕿 o y)) ∧ (∀ o y v, ‖𝕿 o y v‖ ≤ 2*‖v‖) ∧
    (∀ o y, idle d (𝕾 o y)) ∧ (∀ o y v, ‖𝕾 o y v‖ ≤ 3*ε*‖v‖) := by
  have hh (o : Bool) (y : Site L) (v : Wave (Space I (Site L))) :
      ‖𝚷 o y v‖ ≤ ε*‖v‖ :=
    le_of_sq_le_sq ((hv o y v).trans_eq (mul_pow ..).symm) (by positivity)
  have hT : 𝕿 = 𝔘 + 𝚷 := by rw [Aegis.front_eq]; rfl
  have hi₀ (o : Bool) (y : Site L) : idle d (𝕿 o y) := by
    rw [hT]
    exact ((idle_both δ d s i₀ i₁ i₂ i₃ i₄ i₅ P e Q f₀ S h₀ hc).1 o y).plus (hu o y)
  have hb₀ (o : Bool) (y : Site L) (v : Wave (Space I (Site L))) :
      ‖𝕿 o y v‖ ≤ 2*‖v‖ := by
    rw [hT,Pi.add_apply,Pi.add_apply,LinearMap.add_apply]
    exact (norm_add_le _ _).trans ((add_le_add (Aegis.bounded hd hc₀ hP hf h₀ hc δ s e Q S o y v)
      (hh o y v)).trans (by linarith only [mul_le_mul_of_nonneg_right hε' (norm_nonneg v)]))
  have hS : 𝕾 = applyTo 𝔸 𝚷 + Conduit.smear 𝛘 (applyTo 𝔹 𝕿) := by
    rw [Sap.rest,h'.give,whole h h']
  rw [hS]
  refine ⟨hi₀,hb₀,fun o y => ?_,fun o y v => ?_⟩
  · exact ((send_idle d β b i j l W f g U ha i f y).comp (hu o y)).plus
      (Sieve.filter_idle (T:=applyTo 𝔹 𝕿 o)
        (fun x => (send_idle d β b i j l W f g U ha j g x).comp (hi₀ o x)) _ y)
  have hs := Escort.smear (T:=𝕿 o) hd hw ht htr ht' hL hg he hβ ha
    (sq_nonneg (2*‖v‖)) hz b i j l f U v y
    (fun x => pow_le_pow_left₀ (norm_nonneg _) (hb₀ o x v) _)
  have h₂ : ‖Conduit.smear 𝛘 (applyTo 𝔹 𝕿) o y v‖ ≤ ε*(2*‖v‖) :=
    le_of_sq_le_sq (hs.trans ((mul_le_mul_of_nonneg_right hp
      (sq_nonneg _)).trans_eq (mul_pow ..).symm)) (by positivity)
  rw [Pi.add_apply,Pi.add_apply,LinearMap.add_apply]
  exact (norm_add_le _ _).trans ((add_le_add
    ((send_bound hi hl d β b W f g U ha y _).trans (hh o y v)) h₂).trans_eq (by ring))

end Alder
end Moat
