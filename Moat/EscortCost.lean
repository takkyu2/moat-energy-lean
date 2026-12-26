module

public import Moat.EscortList

/-! # Sharp joint budget after adding the moving supplement
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Escort
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ascent Moat.Pane
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Cloud Moat.Axial Moat.Receiver Moat.Mirror
variable {x z H δ w m β u c b : ℝ} {N : ℕ} {ψ : Wave (Site L)} {Z : Finset (Site L)}
    {Q : Bool → J → Site L → ℝ} {e : Bool → Site L → ℝ}
    {θ : ℝ} {I : Type} [Fintype I] [Nonempty I] {i₀ i₁ i₂ i₃ : I}
open Moat.Dual Moat.LocalTest
variable {y : Site L} {o : Bool} {K : Type} [Fintype K]
    {V : Site L → Bool × K → Op I (Site L)} {P : Bool → K → Site L → ℝ}
    {E : Type} [Fintype E] {F : Bool × K → Site L → ℝ}
    {g : Site L → ℝ} {a s : ℝ}
open Moat.Aperture Moat.Across
variable {y₀ y₁ : Site L} {Y W : Finset (Site L)} {f : Site L → ℝ}
    {F₀ : K → Site L → ℝ} {R D : ℝ}
open Moat.Localized
variable {X : Type} [Fintype X]
    {v₀ : J → Site L → Wave (Space I (Site L))} {G : Site L → E → Space I (Site L) → ℂ}
    {κ : Site L → ℝ} {H₀ : Site L → Space I (Site L) → ℂ}
local notation "𝓚" => Cloud.K W (thick L r)
open Moat.Guard Moat.Valve
variable {F₁ : Site L → Space I (Site L) → ℂ}
    {u₀ : J → Site L → Wave (Space I (Site L))}
    {J₀ : Type} [Fintype J₀] {R₀ : Site L → J₀ → Space I (Site L) → ℂ}
variable {U : J → Site L → ℝ} {i j l h : I} {φ : Space I (Site L) → ℂ}
    {B₀ : Site L → ℝ} {v₁ : Wave (Space I (Site L))}
variable {T : Bool → Mirror.Test I L} {P₀ : Mirror.Test I L}
variable {χ : Site L → ℝ} {Z₀ : Finset (Site L)} {n : I} {τ ε : ℝ}
    {V' : Site L → Bool × K → Op I (Site L)} {e₀ : E → Site L → ℝ}
    {F₀' : Bool × K → Site L → ℝ} {A₁ A₂ : Mirror.Test I L}
omit [Nonempty I] in
theorem quota (h₁ : ∀ y v, ‖A₁ y v‖ ≤ ‖v‖) (T : Bool → Mirror.Test I L)
    (d : ℝ) (ψ : Wave (Site L)) :
    Ray.quota d (applyTo A₁ T) ψ ≤ Ray.quota d T ψ := by
  simp only [Ray.quota,applyTo,LinearMap.comp_apply,←map_sum]
  exact sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (h₁ _ _) 2

omit [Nonempty I] in
theorem billing (he : 0 < ε) (h₁ : ∀ y v, ‖A₁ y v‖ ≤ ‖v‖)
    (V V' : Site L → Bool × K → Op I (Site L)) (d : ℝ) (ψ : Wave (Site L)) :
    Relay.energy d (carry A₁ V+V') ψ ≤
      (1+ε)*Relay.energy d V ψ+(1+1/ε)*Relay.energy d V' ψ := by
  rw [Relay.energy,Relay.energy,Relay.energy,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  simp only [Pi.add_apply,LinearMap.add_apply]
  exact (joint_list he (fun k => carry A₁ V y k (record I d ψ))
    (fun k => V' y k (record I d ψ))).trans
    (add_le_add (mul_le_mul_of_nonneg_left (carry_le h₁ V y _) (by positivity)) le_rfl)

theorem energy_small (hd : 1 < d) (hu : ‖ψ‖ = 1)
    (hx : 0 < x^4) (h : ∀ y v, ∑ k, ‖V' y k v‖^2 ≤ ε^2*(1/x^4*‖v‖^2)) :
    x^4*Relay.energy d V' ψ ≤ ε^2*volume L := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ)
    (fun y _ => h y (record I d ψ))) hx.le).trans_eq ?_
  rw [preserve I hd,hu,sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow,volume]
  have hx' : x ≠ 0 := fun h => by simp [h] at hx
  field_simp

theorem charge (hd : 1 < d) (hu : ‖ψ‖ = 1) (hx : 0 < x^4) (he : 0 < ε)
    (h₁ : ∀ y v, ‖A₁ y v‖ ≤ ‖v‖) (h₂ : ∀ y v, ∑ k, ‖V' y k v‖^2 ≤ ε^2*(1/x^4*‖v‖^2))
    (T : Bool → Mirror.Test I L) (V : Site L → Bool × K → Op I (Site L)) :
    Ray.quota d (applyTo A₁ T) ψ + x^4*Relay.energy d (carry A₁ V+V') ψ ≤
      (1+ε)*(Ray.quota d T ψ+x^4*Relay.energy d V ψ)+(ε+ε^2)*volume L := by
  have hh := mul_le_mul_of_nonneg_left (billing he h₁ V V' d ψ) hx.le
  have hq := quota h₁ T d ψ
  have hq₀ : 0 ≤ ε*Ray.quota d T ψ :=
    mul_nonneg he.le (sum_nonneg fun _ _ => sq_nonneg _)
  have hV := mul_le_mul_of_nonneg_left (energy_small hd hu hx h₂)
    (by positivity : 0 ≤ 1+1/ε)
  rw [show (1+1/ε)*(ε^2*volume L) = (ε+ε^2)*volume L by field_simp;ring] at hV
  linarith only [hh,hq,hq₀,hV]

theorem cost (hd : 1 < d) (hu : ‖ψ‖ = 1) (hx : 0 < x^4) (he : 0 < ε)
    (hp : Palette i₀ i₁ i₂ i₃) (hm : 0 < m) (hf : Mirror.fee I d*(area f/volume L) ≤ m)
    (h₁ : ∀ y v, ‖A₁ y v‖ ≤ ‖v‖) (h₂ : ∀ y v, ∑ k, ‖V' y k v‖^2 ≤ ε^2*(1/x^4*‖v‖^2))
    (F : Bool × K → Site L → ℝ) (e₀ : E → Site L → ℝ) (Q : Bool → J → Site L → ℝ) (z : ℝ) :
    let T := prime d x z i₀ i₁ i₂ i₃ F e₀ Q f hx hm
    let V := bank d x z i₀ i₁ i₂ i₃ F e₀ Q f hx hm
    Ray.quota d (applyTo A₁ T) ψ+x^4*Relay.energy d (carry A₁ V+V') ψ ≤
      (1+ε)*outlay x z F e₀ Q ψ+(ε+ε^2)*volume L := by
  intro T V
  have hb : Ray.quota d T ψ+x^4*Relay.energy d V ψ ≤ outlay x z F e₀ Q ψ :=
    (le_div_iff₀' (by positivity)).mpr (shared hd hp hf F e₀ Q hx hm z hu)
  exact (charge hd hu hx he h₁ h₂ T V).trans
    (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl)

end Escort
end Moat
