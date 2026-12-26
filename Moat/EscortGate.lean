module

public import Moat.EscortSingle
public import Moat.RovingKernel

/-! # Commuting the second test through foreign colours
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
def reserve (d β b : ℝ) (j l : I) (W : Finset (Site L)) (g : Site L → ℝ)
    (U : J → Site L → ℝ) (y : Site L) :=
  Guard.join (Guard.list β (Cloud.M W y) (Axial.field d j g)) (scaled b (port d l U y))

def handle (d β b : ℝ) (i j l : I) (W : Finset (Site L)) (f g : Site L → ℝ)
    (U : J → Site L → ℝ) (ha : 0 < a) (y : Site L) :=
  shaft (Axial.field d i f y) (reserve d β b j l W g U y) ha

def send (d β b : ℝ) (i j l : I) (W : Finset (Site L)) (f g : Site L → ℝ)
    (U : J → Site L → ℝ) (ha : 0 < a) (h : I) (B : Site L → ℝ) (y : Site L) :=
  raise (Axial.field d h B y) ∘ₗ handle d β b i j l W f g U ha y

omit [Nonempty I] [Fintype J] in
theorem reserve_out (hj : ∀ x, overlap φ (Axial.field d j g x) = 0)
    (hl : ∀ k, overlap φ (port d l U y k) = 0) (β b : ℝ) (W : Finset (Site L)) :
    ∀ k, overlap φ (reserve d β b j l W g U y k) = 0 := by
  rintro (x|k) <;> apply Record.orth_rev
  · change overlap (Guard.scale _ (Axial.field d j g x)) φ = 0
    rw [overlap_scale,Record.orth_rev (hj x),mul_zero]
  change overlap (Guard.scale _ (port d l U y k)) φ = 0
  rw [overlap_scale,Record.orth_rev (hl k),mul_zero]

omit [Nonempty I] in
theorem send_down (hi : overlap φ (Axial.field d i f y) = 0)
    (hj : ∀ x, overlap φ (Axial.field d j g x) = 0)
    (hl : ∀ k, overlap φ (port d l U y k) = 0)
    (hh : overlap φ (Axial.field d h B₀ y) = 0)
    (β b : ℝ) (W : Finset (Site L)) (ha : 0 < a) :
    quiet φ (send d β b i j l W f g U ha h B₀ y) := by
  intro v
  simp only [send,handle,LinearMap.comp_apply,lower_raise,hh,zero_smul,add_zero,
    arm_down ha hi (reserve_out hj hl β b W)]

theorem commute_raise (z w : X → ℂ) (v : Wave X) :
    raise z (raise w v) = raise w (raise z v) := by
  apply Valve.ext
  intro u
  rw [raise_adj,raise_adj,raise_adj,raise_adj,lower_comm]

omit [Nonempty I] in
theorem send_up (hi : overlap φ (Axial.field d i f y) = 0)
    (hj : ∀ x, overlap φ (Axial.field d j g x) = 0)
    (hl : ∀ k, overlap φ (port d l U y k) = 0)
    (β b : ℝ) (W : Finset (Site L)) (ha : 0 < a)
    (h : I) (B₀ : Site L → ℝ) (v : Wave (Space I (Site L))) :
    raise φ (send d β b i j l W f g U ha h B₀ y v) =
      send d β b i j l W f g U ha h B₀ y (raise φ v) := by
  simp only [send,handle,LinearMap.comp_apply,commute_raise φ (Axial.field _ _ _ _),
    arm_up ha hi (reserve_out hj hl β b W)]

omit [Nonempty I] in
theorem send_idle (d β b : ℝ) (i j l : I) (W : Finset (Site L)) (f g : Site L → ℝ)
    (U : J → Site L → ℝ) (ha : 0 < a) (h : I) (B₀ : Site L → ℝ) (y : Site L) :
    idle d (send d β b i j l W f g U ha h B₀ y) :=
  fun _ hφ => send_down (hφ _ _) (fun _ => hφ _ _) (fun _ => hφ _ _) (hφ _ _) β b W ha

theorem send_low (hd : 1 < d) (hf : ∀ k, δ ≤ height k → f k = 0)
    (hg : ∀ k, δ ≤ height k → g k = 0) (hU : Receiver.inside δ U)
    (hB : ∀ k, δ ≤ height k → B₀ k = 0) (β b : ℝ) (i j l : I)
    (W : Finset (Site L)) (ha : 0 < a) (h : I) (y : Site L) :
    Relay.restricted δ d (send d β b i j l W f g U ha h B₀ y) :=
  fun k hk => send_down (Relay.packet_zero hd i f y k (hf k hk))
    (fun x => Relay.packet_zero hd j g x k (hg k hk)) (hU.avoids hd l y k hk)
    (Relay.packet_zero hd h B₀ y k (hB k hk)) β b W ha

omit [Nonempty I] [Fintype J] in
theorem separate (hj : i ≠ j) (hl : i ≠ l) (d β b : ℝ) (W : Finset (Site L))
    (f g : Site L → ℝ) (U : J → Site L → ℝ) (y : Site L) :
    Apart (singleton (Axial.field d i f y)) (reserve d β b j l W g U y) :=
  fun _ => reserve_out (fun _ => Mirror.separate hj _ _ _)
    (fun _ => Mirror.separate hl _ _ _) β b W

omit [Nonempty I] in
theorem send_bound (hj : i ≠ j) (hl : i ≠ l) (d β b : ℝ) (W : Finset (Site L))
    (f g : Site L → ℝ) (U : J → Site L → ℝ) (ha : 0 < a) (y : Site L)
    (v : Wave (Space I (Site L))) :
    ‖send d β b i j l W f g U ha i f y v‖ ≤ ‖v‖ := by
  rw [send,handle,arm_gate]
  exact contraction (separate hj hl d β b W f g U y) ha v

end Escort
end Moat
