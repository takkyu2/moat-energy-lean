module

public import Moat.EscortFilter

/-! # Unshifted and moving tests including the final private creation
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
variable {n : I} {σ : K → Site L → ℝ} {μ : K → Site L → ℂ}
    {V₁ : Site L → K → Op I (Site L)} {A₀ : K → Op I (Site L)} {p₁ : K → Site L}
    {T : Mirror.Test I L}
def carry (T : Mirror.Test I L) (V : Site L → Bool × K → Op I (Site L)) (y : Site L)
    (k : Bool × K) := T y ∘ₗ V y k

theorem drop (h : Frame r Z) (x y : Site L) {B C : ℝ} (hc : 0 ≤ C) (hb : C ≤ B) :
    (‖brick Z x y‖^4)^2*C ≤ B :=
  (mul_le_of_le_one_left hc (pow_le_one₀ (by positivity)
    (pow_le_one₀ (norm_nonneg _) (brick_le h.pos x y)))).trans hb

theorem smear (hd : 1 < d) (hw : Admissible (8*r) W)
    (ht : 0 < t) (htr : t ≤ 8*r) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L)
    (hg : ∀ k, |g k| ≤ 1) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hβ : 0 < β) (ha : 0 < a) (hb : 0 ≤ B) (hz : Frame r Z)
    (b : ℝ) (i j l : I) (f : Site L → ℝ) (U : J → Site L → ℝ)
    (v : Wave (Space I (Site L))) (x : Site L)
    (hT : ∀ y, ‖T y v‖^2 ≤ B) :
    ‖Sieve.filterTest (Roving.pad Z W r)
      (fun y => send d β b i j l W f g U ha j g y ∘ₗ T y) x v‖^2 ≤
      price I d r t a β*B := by
  have hh := filtered (K:=Unit) (Z:=Z) (σ:=fun _ => Roving.pad Z W r)
    (A₀:=fun _ => LinearMap.id) (V₁:=fun y _ => T y) (μ:=fun _ y => brick Z x y ^ 4)
    hd hw ht htr ht' hL hg he hβ ha hb b i j l f U v x
    (fun _ y => Roving.kernel_zero hw Z x y) (fun _ _ => norm_pow ..) (fun _ _ _ => rfl)
    (fun y => by rw [Fintype.sum_unique];exact drop hz x y (sq_nonneg _) (hT y))
  rw [Fintype.sum_unique] at hh
  exact hh

theorem moving (hd : 1 < d) (hw : Admissible (8*r) W)
    (ht : 0 < t) (htr : t ≤ 8*r) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L)
    (hg : ∀ k, |g k| ≤ 1) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hβ : 0 < β) (ha : 0 < a) (hb : 0 ≤ B) (hz : Frame r Z)
    (b : ℝ) (i j l : I) (f : Site L → ℝ) (U : J → Site L → ℝ)
    (v : Wave (Space I (Site L))) (x : Site L)
    (c : K → Site L) (hV : ∀ y, ∑ k, ‖V y k v‖^2 ≤ B) :
    ∑ k, ‖Conduit.modulate (Roving.pad Z W r) c
      (carry (send d β b i j l W f g U ha j g) V) x k v‖^2 ≤
      price I d r t a β*B :=
  filtered (Z:=Z) (σ:=fun k : Bool × K => fun p => Roving.pad Z W r (p-c k.2))
    (A₀:=fun _ => LinearMap.id) (V₁:=V) (μ:=fun k y => Roving.multiplier Z (c k.2) x y)
    hd hw ht htr ht' hL hg he hβ ha hb b i j l f U v x
    (fun k y => Roving.kernel_eq hw Z (c k.2) x y)
    (fun k y => Roving.modulus Z (c k.2) x y) (fun _ _ _ => rfl)
    (fun y => drop hz x y (sum_nonneg fun _ _ => sq_nonneg _) (hV y))

theorem moving_up (hd : 1 < d) (hw : Admissible (8*r) W)
    (ht : 0 < t) (htr : t ≤ 8*r) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L)
    (hg : ∀ k, |g k| ≤ 1) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hβ : 0 < β) (ha : 0 < a) (hb : 0 ≤ B)
    (b : ℝ) (hi : n ≠ i) (hj : n ≠ j) (hl : n ≠ l) (f : Site L → ℝ)
    (U : J → Site L → ℝ) (v : Wave (Space I (Site L))) (x : Site L)
    (c : K → Site L) {Q : Bool → E → Site L → ℝ}
    (hV : ∀ y, (‖brick Z x y‖^4)^2*(∑ k, ‖Roving.outgoing d n Q V x y k v‖^2) ≤ B) :
    ∑ k, ‖Relay.privateList d n (byAxis K Q) (Conduit.modulate (Roving.pad Z W r) c
      (carry (send d β b i j l W f g U ha j g) V)) x k v‖^2 ≤
      price I d r t a β*B :=
  filtered (Z:=Z) (σ:=fun k : (Bool × K) × E => fun p => Roving.pad Z W r (p-c k.1.2))
    (A₀:=fun k => raise (port d n (Q k.1.1) x k.2)) (V₁:=fun y k => V y k.1)
    (μ:=fun k y => Roving.multiplier Z (c k.1.2) x y)
    hd hw ht htr ht' hL hg he hβ ha hb b i j l f U v x
    (fun k y => Roving.kernel_eq hw Z (c k.1.2) x y)
    (fun k y => Roving.modulus Z (c k.1.2) x y)
    (fun _ _ w => send_up (Mirror.separate hi _ _ _) (fun _ => Mirror.separate hj _ _ _)
      (fun _ => Mirror.separate hl _ _ _) β b W ha j g w)
    hV

end Escort
end Moat
