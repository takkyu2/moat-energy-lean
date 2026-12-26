module

public import Moat.EscortTransport

/-! # Norm accounting for a full modulated output list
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
def combine (A₁ A₂ : Mirror.Test I L) (χ : Site L → ℝ) (c : K → Site L)
    (V : Site L → Bool × K → Op I (Site L)) :=
  carry A₁ V+Conduit.modulate χ c (carry A₂ V)

omit [Nonempty I] [Fintype K] in
theorem combine_idle (h₁ : ∀ y, idle d (A₁ y)) (h₂ : ∀ y, idle d (A₂ y))
    (hv : ∀ y k, idle d (V y k)) (χ : Site L → ℝ) (c : K → Site L) (y : Site L) (k : Bool × K) :
    idle d (combine A₁ A₂ χ c V y k) :=
  ((h₁ y).comp (hv y k)).plus
    (Sieve.filter_idle (T:=fun y => A₂ y ∘ₗ V y k) (fun x => (h₂ x).comp (hv x k)) _ _)

omit [Nonempty I] [Fintype K] in
theorem combine_low (h₁ : ∀ y, Relay.restricted δ d (A₁ y))
    (h₂ : ∀ y, Relay.restricted δ d (A₂ y)) (hv : ∀ y k, Relay.restricted δ d (V y k))
    (χ : Site L → ℝ) (c : K → Site L) (y : Site L) (k : Bool × K) :
    Relay.restricted δ d (combine A₁ A₂ χ c V y k) := by
  intro p hp v
  simp only [combine,Pi.add_apply,LinearMap.add_apply,carry,LinearMap.comp_apply,
    Conduit.modulate,Sieve.filterTest,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    map_add,h₁ _ p hp _,h₂ _ p hp _,hv _ _ p hp _]

theorem young {Y₀ : Type} [NormedAddCommGroup Y₀] (he : 0 < ε) (v w : Y₀) :
    ‖v+w‖^2 ≤ (1+ε)*‖v‖^2+(1+1/ε)*‖w‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  field_simp
  nlinarith only [sq_nonneg (ε*‖v‖-‖w‖)]

theorem joint_list {Y₀ : Type} [NormedAddCommGroup Y₀] (he : 0 < ε) (v w : J → Y₀) :
    ∑ k, ‖v k+w k‖^2 ≤ (1+ε)*(∑ k, ‖v k‖^2)+(1+1/ε)*∑ k, ‖w k‖^2 := by
  simp_rw [mul_sum,←sum_add_distrib]
  exact sum_le_sum fun k _ => young he _ _

theorem double {Y₀ : Type} [NormedAddCommGroup Y₀] {v w : J → Y₀}
    (hv : ∑ k, ‖v k‖^2 ≤ B) (hw : ∑ k, ‖w k‖^2 ≤ B) :
    ∑ k, ‖v k+w k‖^2 ≤ 4*B := by
  have hh := joint_list zero_lt_one v w
  rw [div_one] at hh
  linarith only [hv,hw,hh]

omit [Nonempty I] [NeZero L] [Fintype I] in
theorem carry_le (h₁ : ∀ y v, ‖A₁ y v‖ ≤ ‖v‖) (V : Site L → Bool × K → Op I (Site L))
    (y : Site L) (v : Wave (Space I (Site L))) :
    ∑ k, ‖carry A₁ V y k v‖^2 ≤ ∑ k, ‖V y k v‖^2 :=
  sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (h₁ _ _) _

omit [Nonempty I] in
theorem carry_up (hn : Clear n i j l) (hj : i ≠ j) (hl : i ≠ l)
    (d β b : ℝ) (W : Finset (Site L)) (f g : Site L → ℝ) (U : J → Site L → ℝ)
    (ha : 0 < a) (Q : Bool → E → Site L → ℝ) (V : Site L → Bool × K → Op I (Site L))
    (y : Site L) (v : Wave (Space I (Site L))) :
    let H := send d β b i j l W f g U ha i f
    ∑ k, ‖Relay.privateList d n (byAxis K Q) (carry H V) y k v‖^2 ≤
      ∑ k, ‖Relay.privateList d n (byAxis K Q) V y k v‖^2 := by
  intro H
  simp only [H,Relay.privateList,carry,LinearMap.comp_apply,hn.up]
  exact sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (send_bound hj hl _ _ _ _ _ _ _ _ _ _) _

omit [Nonempty I] in
theorem add_up {Q : Bool → E → Site L → ℝ} (n : I) (d : ℝ) (y : Site L)
    (v : Wave (Space I (Site L)))
    (hV : ∑ k, ‖Relay.privateList d n (byAxis K Q) V y k v‖^2 ≤ B)
    (hV' : ∑ k, ‖Relay.privateList d n (byAxis K Q) V' y k v‖^2 ≤ B) :
    ∑ k, ‖Relay.privateList d n (byAxis K Q) (V+V') y k v‖^2 ≤ 4*B := by
  simpa only [Relay.privateList,Pi.add_apply,LinearMap.comp_apply,LinearMap.add_apply,
    map_add] using double hV hV'

end Escort
end Moat
