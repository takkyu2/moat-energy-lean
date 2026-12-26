module

public import Moat.EscortAssembly

/-! # A uniform small norm for the two folded supplementary tests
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
variable {Q₀ : Bool → J₀ → Site L → ℝ}
local notation "𝒵" => pieces L r
theorem extra_test {β₀ Λ : ℝ} (p : Zone x z) (hd : 1 < d) (hp : Scheme i₀ i₁ i₂ i₃ i j l)
    (hw : Admissible (8*r) W) (hz : Frame r 𝒵)
    (ht : 0 < t) (htr : t ≤ 8*r) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L)
    (hg : ∀ k, |g k| ≤ 1) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hβ : 0 < β) (ha : 0 < a) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hcost : price I d r t a β ≤ ε^2)
    (hm : 0 < m) (hf : Mirror.fee I d*(area f/volume L) ≤ m) (hβ₀ : 0 < β₀)
    (hZ : Frame s Z) (hs : s = R*x^2*z^2) (hu : u = Λ*Ascent.width x z)
    (hu₀ : 0 < u) (hu' : u ≤ 1/100) (hus : u ≤ 14*s) (hτ : τ ≤ u) (hl : 1 ≤ u*L)
    (hR : Beacon.fee I d * (R*Λ) + 1/β₀^2 ≤ ε^2)
    (hF : Receiver.disjoint (clip Z θ τ))
    (b : ℝ) (U : J → Site L → ℝ) (Q₀ : Bool → J₀ → Site L → ℝ) :
    let V := bank d x z i₀ i₁ i₂ i₃ (clip Z θ τ) (parts Z (Axial.scarf θ τ u β₀))
      Q₀ f (pow_pos p.pos 4) hm
    let A₁ := send d β b i j l W f g U ha i f
    let A₂ := send d β b i j l W f g U ha j g
    let T := Beacon.whole d i₀ i₁ Z θ τ u V
    let S := Conduit.errorTest d i₀ i₁ Z θ τ u (Roving.pad 𝒵 W r) (carry A₁ V) (carry A₂ V)
    (∀ o y, idle d (T o y)) ∧ (∀ o y v, ‖T o y v‖ ≤ 2*‖v‖) ∧
    (∀ o y, idle d (S o y)) ∧ (∀ o y v, ‖S o y v‖ ≤ 3*ε*‖v‖) := by
  intro V A₁ A₂ T S
  have hx := pow_pos p.pos 4
  let F := clip Z θ τ
  let E := parts Z (Axial.scarf θ τ u β₀)
  obtain ⟨hi,hb⟩ := Beacon.small p hd hm hf hβ₀ hε hZ hs hu hu₀ hu' hus hτ hl hR
    i₀ i₁ i₂ i₃ θ Q₀
  have hT : T = prime d x z i₀ i₁ i₂ i₃ F E Q₀ f hx hm +
      Beacon.supplement d x z i₀ i₁ i₂ i₃ Z θ τ u β₀ Q₀ f hx hm :=
    Beacon.whole_bank d x z i₀ i₁ i₂ i₃ Z θ τ u β₀ Q₀ f hx hm
  have hi₀ (o : Bool) (y : Site L) : idle d (T o y) := by
    rw [hT]
    exact (prime_idle d x z i₀ i₁ i₂ i₃ F E Q₀ f hx hm o y).plus (hi o y)
  have hb₀ (o : Bool) (y : Site L) (v : Wave (Space I (Site L))) : ‖T o y v‖ ≤ 2*‖v‖ := by
    rw [hT,Pi.add_apply,Pi.add_apply,LinearMap.add_apply]
    exact (norm_add_le _ _).trans ((add_le_add (prime_bound hd hp.base hF hf E Q₀ hx hm z o y v)
      (hb o y v)).trans (by nlinarith only [mul_le_mul_of_nonneg_right hε' (norm_nonneg v)]))
  have hS : S = applyTo A₁ (Beacon.supplement d x z i₀ i₁ i₂ i₃ Z θ τ u β₀ Q₀ f hx hm) +
      Conduit.smear (Roving.pad 𝒵 W r) (applyTo A₂ T) := by
    dsimp only [S,A₁,A₂,Conduit.errorTest]
    rw [hp.second.give,whole hp.first hp.second]
    rfl
  rw [hS]
  refine ⟨hi₀,hb₀,fun o y => ?_,fun o y v => ?_⟩
  · exact ((send_idle d β b i j l W f g U ha i f y).comp (hi o y)).plus
      (Sieve.filter_idle (T:=applyTo A₂ T o)
        (fun x => (send_idle d β b i j l W f g U ha j g x).comp (hi₀ o x)) _ y)
  have hh := smear (T:=T o) hd hw ht htr ht' hL hg he hβ ha
    (sq_nonneg (2*‖v‖)) hz b i j l f U v y
    (fun x => pow_le_pow_left₀ (norm_nonneg _) (hb₀ o x v) _)
  have h₂ : ‖Conduit.smear (Roving.pad 𝒵 W r) (applyTo A₂ T) o y v‖ ≤ ε*(2*‖v‖) :=
    le_of_sq_le_sq (hh.trans ((mul_le_mul_of_nonneg_right hcost
      (sq_nonneg _)).trans_eq (mul_pow ..).symm)) (by positivity)
  rw [Pi.add_apply,Pi.add_apply,LinearMap.add_apply]
  exact (norm_add_le _ _).trans ((add_le_add
    ((send_bound hp.extra hp.guard d β b W f g U ha y _).trans (hb o y v)) h₂).trans_eq (by ring))

end Escort
end Moat
