module

public import Moat.EscortCost

/-! # Row and outgoing bounds with both tests in place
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
theorem forward (p : Zone x z) (hd : 1 < d) (hp : Scheme i₀ i₁ i₂ i₃ i j l)
    (hw : Admissible (8*r) W) (hz : Frame r 𝒵)
    (ht : 0 < t) (htr : t ≤ 8*r) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L)
    (hg : ∀ k, |g k| ≤ 1) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hβ : 0 < β) (ha : 0 < a) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hcost : price I d r t a β ≤ ε^2)
    (hr : extent 1*r ≤ 1/2) (hl : 1 ≤ r*L) (hn : Narrow r (bothAxes Q₀))
    (hB : 0 ≤ B) (hq : ∀ o, ∑ k, area (Q₀ o k) ≤ B*Ascent.width x z*volume L)
    (hm : 0 < m) (hf : Mirror.fee I d*(area f/volume L) ≤ m)
    (b : ℝ) (U : J → Site L → ℝ) (F : Bool × K → Site L → ℝ)
    (e₀ : E → Site L → ℝ) (c : K → Site L) :
    let V := bank d x z i₀ i₁ i₂ i₃ F e₀ (Roving.grid 𝒵 Q₀) f (pow_pos p.pos 4) hm
    let A₁ := send d β b i j l W f g U ha i f
    let A₂ := send d β b i j l W f g U ha j g
    let χ := Roving.pad 𝒵 W r
    let V' := Conduit.modulate χ c (carry A₂ V)
    let V₀ := combine A₁ A₂ χ c V
    (∀ y v, ∑ k, ‖V' y k v‖^2 ≤ ε^2*(1/x^4*‖v‖^2)) ∧
    (∀ y v, ∑ k, ‖V₀ y k v‖^2 ≤ 4/x^4*‖v‖^2) ∧
    (∀ y v, ∑ k, ‖Relay.privateList d i₂ (byAxis K Q₀) V₀ y k v‖^2 ≤
      (4*Roving.cost I d B)/(x^2*z^2)*‖v‖^2) := by
  intro V A₁ A₂ χ V' V₀
  have hx := pow_pos p.pos 4
  have he' := pow_le_one₀ hε.le hε' (n:=2)
  have h₁ : ∀ y v, ‖A₁ y v‖ ≤ ‖v‖ := send_bound hp.extra hp.guard d β b W f g U ha
  have hV : ∀ y v, ∑ k, ‖V y k v‖^2 ≤ 1/x^4*‖v‖^2 :=
    row_bound (r:=d) (i:=i₀) (o:=i₁) (j:=i₂) (s:=x*z) (p:=F) (e:=e₀)
      (Q:=bothAxes (Roving.grid 𝒵 Q₀)) (ha:=hx) (U:=start d i₃ f hm) (seed_bound hd i₃ hm hf)
  have hV' (y : Site L) (v : Wave (Space I (Site L))) :
      ∑ k, ‖V' y k v‖^2 ≤ ε^2*(1/x^4*‖v‖^2) :=
    (moving hd hw ht htr ht' hL hg he hβ ha (by positivity) hz b i j l f U v y c
      (fun x => hV x v)).trans (mul_le_mul_of_nonneg_right hcost (by positivity))
  refine ⟨hV',fun y v => ?_,fun y v => ?_⟩
  · have h₂ := (hV' y v).trans (mul_le_of_le_one_left (by positivity) he')
    exact (double ((carry_le h₁ V y v).trans (hV y v)) h₂).trans_eq (by ring)
  have h₀ := zero_le_one.trans (Roving.cost_one hd hB I)
  have hr₀ : 0 ≤ Roving.cost I d B/(x^2*z^2)*‖v‖^2 := by positivity
  have hsame := Roving.same p hd hz hr hl hn hB hq hx hm hf i₀ i₁ i₂ i₃ F e₀ y v
  have hres := Roving.bound p hd hz hr hl hn hB hq hx hm hf i₀ i₁ i₂ i₃ F e₀ y
  have hh := moving_up (V:=V) (Q:=Q₀) (Z:=𝒵) hd hw ht htr ht' hL hg he hβ ha hr₀ b
    hp.last.hi hp.last.hj hp.last.hl f U v y c (fun x => hres x v)
  exact (add_up i₂ d y v ((carry_up hp.last hp.extra hp.guard d β b W f g U ha Q₀ V y v).trans hsame)
    (hh.trans (mul_le_of_le_one_left hr₀ (hcost.trans he')))).trans_eq (by ring)

end Escort
end Moat
