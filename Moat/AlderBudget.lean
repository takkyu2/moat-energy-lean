module

public import Moat.AlderFront
public import Moat.EscortCost

/-! # Cost of the primary and both parts of the rear filter at arbitrary density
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

variable {A₁ : Mirror.Test I L} {V' : Site L → Bool × K → Op I (Site L)}
theorem small (hd : 1 < d) (hu : ‖ψ‖ = 1)
    (hx : 0 < a₀) (h : ∀ y v, ∑ k, ‖V' y k v‖^2 ≤ ε^2*(1/a₀*‖v‖^2)) :
    a₀*Relay.energy d V' ψ ≤ ε^2*volume L := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ)
    (fun y _ => h y (record I d ψ))) hx.le).trans_eq ?_
  rw [preserve I hd,hu,sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow,volume]
  field_simp

theorem charge_aux (hd : 1 < d) (hu : ‖ψ‖ = 1) (hx : 0 < a₀) (he : 0 < ε)
    (h₁ : ∀ y v, ‖A₁ y v‖ ≤ ‖v‖) (h₂ : ∀ y v, ∑ k, ‖V' y k v‖^2 ≤ ε^2*(1/a₀*‖v‖^2))
    (T : Bool → Mirror.Test I L) (V : Site L → Bool × K → Op I (Site L)) :
    Ray.quota d (applyTo A₁ T) ψ + a₀*Relay.energy d (carry A₁ V+V') ψ ≤
      (1+ε)*(Ray.quota d T ψ+a₀*Relay.energy d V ψ)+(ε+ε^2)*volume L := by
  have hh := mul_le_mul_of_nonneg_left (billing he h₁ V V' d ψ) hx.le
  have hq := quota h₁ T d ψ
  have hq₀ : 0 ≤ ε*Ray.quota d T ψ :=
    mul_nonneg he.le (sum_nonneg fun _ _ => sq_nonneg _)
  have hV := mul_le_mul_of_nonneg_left (small hd hu hx h₂)
    (by positivity : 0 ≤ 1+1/ε)
  rw [show (1+1/ε)*(ε^2*volume L) = (ε+ε^2)*volume L by field_simp;ring] at hV
  linarith only [hh,hq,hq₀,hV]


theorem restricted (hd : 1 < d) (hf : Mirror.fee I d*(area f₀/volume L) ≤ c₀)
    (y : Site L) (v : Wave (Space I (Site L))) :
    ∑ k, ‖𝔙 y k v‖^2 ≤ 1/a₀*‖v‖^2 := by
  have hu : ‖start d i₃ f₀ hc y v‖^2 ≤ ‖v‖^2 := by
    simpa only [one_mul] using Receiver.seed_bound hd i₃ hc hf y v
  exact (Receiver.limited (port d i₀ P y)
    (Aegis.reserve δ a₀ d s i₁ i₂ i₄ i₅ e Q S y) h₀ (start d i₃ f₀ hc y v)).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))

theorem budget (hd : 1 < d) (hw : Admissible (8*r) W)
    (ht : 0 < t) (htr : t ≤ 8*r) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L)
    (hg : ∀ k, |g k| ≤ 1) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hβ : 0 < β) (hp : 𝑮 ≤ ε^2) (hε : 0 < ε)
    (hi : i ≠ j) (hl : i ≠ l)
    (hz : Frame r Z) (hδ : 0 < δ) (h₁ : 1 ≤ δ*L) (h : Clear i₀ i j l)
    (hc₀ : Colors i₀ i₁ i₂ i₃ i₄ i₅) (hf : Mirror.fee I d*(area f₀/volume L) ≤ c₀)
    (hu : ‖ψ‖ = 1) :
    4*a₀*(Ray.quota d 𝕭 ψ+a₀*Relay.energy d 𝑻 ψ) ≤
      (1+ε)*(a₀*volume L+(∑ k, Spectral.mass ψ (P k))+
        (((∑ k, Spectral.mass ψ (e k))+s^2*∑ k, Spectral.mass ψ (bothAxes Q k))+a₀*𝑅))+
          4*a₀*((ε+ε^2)*volume L) := by
  have hT (x : Site L) (v : Wave (Space I (Site L))) :
      ∑ k, ‖Conduit.modulate 𝛘 q (carry 𝔹 𝔙) x k v‖^2 ≤ ε^2*(1/a₀*‖v‖^2) :=
    (moving (V:=𝔙) hd hw ht htr ht' hL hg he hβ ha (by positivity : 0 ≤ 1/a₀*‖v‖^2)
      hz b i j l f U v x q (fun y => restricted hd hf y v)).trans
      (mul_le_mul_of_nonneg_right hp (by positivity))
  have hh := charge_aux hd hu h₀ hε (send_bound hi hl d β b W f g U ha) hT 𝔘 𝔙
  have hu₀ := Aegis.budget hd hc₀ hf hδ h₁ h₀ hc s P e Q S hu
  rw [primary h]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*a₀)).trans ?_
  rw [mul_add (4*a₀),mul_left_comm (4*a₀) (1+ε)]
  exact add_le_add (mul_le_mul_of_nonneg_left hu₀ (by positivity)) le_rfl

end Alder
end Moat
