module

public import Moat.EscortGate

/-! # Propagation through any filtered list with the prescribed kernel majorant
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
def price (I : Type) [Fintype I] (d r t a β : ℝ) :=
  Mirror.fee I d*(96*(8*r)*t*4000000)/a+4000000^3/β^2

theorem price_pos (hd : 1 < d) (hr : 0 < r) (ht : 0 < t) (ha : 0 < a)
    (hβ : 0 < β) (I : Type) [Fintype I] [Nonempty I] : 0 < price I d r t a β := by
  have := Mirror.fee_pos I hd
  unfold price
  positivity

theorem filtered (hd : 1 < d) (hw : Admissible (8*r) W)
    (ht : 0 < t) (htr : t ≤ 8*r) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L)
    (hg : ∀ k, |g k| ≤ 1) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hβ : 0 < β) (ha : 0 < a) (hb : 0 ≤ B)
    (b : ℝ) (i j l : I) (f : Site L → ℝ) (U : J → Site L → ℝ)
    (v : Wave (Space I (Site L))) (x : Site L)
    (hσ : ∀ k y, packet (σ k) x y = (Cloud.K W (thick L (8*r)) x y:ℂ)*μ k y)
    (hμ : ∀ k y, ‖μ k y‖ = ‖brick Z x y‖^4)
    (hc : ∀ k y w, A₀ k (send d β b i j l W f g U ha j g y w) =
      send d β b i j l W f g U ha j g y (A₀ k w))
    (hV : ∀ y, (‖brick Z x y‖^4)^2*(∑ k, ‖A₀ k (V₁ y k v)‖^2) ≤ B) :
    ∑ k, ‖A₀ k (Sieve.filterTest (σ k)
      (fun y => send d β b i j l W f g U ha j g y ∘ₗ V₁ y k) x v)‖^2 ≤
      price I d r t a β*B := by
  let u (k : K) (y : Site L) := μ k y • A₀ k (V₁ y k v)
  have hu (y : Site L) : ∑ k, ‖u k y‖^2 ≤ B := by
    simpa only [u,norm_smul,mul_pow,hμ,←mul_sum] using hV y
  have hh := weighted hd j hw ht htr ht' hL hg he hβ ha hb (Axial.field d i f)
    (G:=reserve d β b j l W g U) (fun _ => Guard.left _ _) hu x
  refine le_trans (le_of_eq ?_) hh
  apply sum_congr rfl
  intro k _
  simp only [Sieve.filterTest,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,
    LinearMap.comp_apply,hσ,map_smul,mul_smul,hc,u]
  rfl

end Escort
end Moat
