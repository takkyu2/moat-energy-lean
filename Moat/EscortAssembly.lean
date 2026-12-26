module

public import Moat.EscortForward

/-! # Joint cost, signal, colour and support bounds on the concrete family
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
theorem joint_norm (hd : 1 < d) (hp : Palette i₀ i₁ i₂ i₃)
    (hm : 0 < m) (hf : Mirror.fee I d*(area f/volume L) ≤ m)
    (F : Bool × K → Site L → ℝ) (e₀ : E → Site L → ℝ)
    (Q : Bool → J → Site L → ℝ) (hx : 0 < x^4) (z : ℝ)
    (y : Site L) (v : Wave (Space I (Site L))) :
    ‖∑ o, prime d x z i₀ i₁ i₂ i₃ F e₀ Q f hx hm o y v‖ ≤ ‖v‖ := by
  rw [prime,view_sum]
  have hh := contraction (apart_extra hp.left hp.right d (x*z) F e₀ Q y) hx
    (start d i₃ f hm y v)
  exact hh.trans (le_of_sq_le_sq (Record.seed_bound (seed_size hd hf i₃ y) hm v) (norm_nonneg _))

theorem assembly (p : Zone x z) (hd : 1 < d) (hp : Scheme i₀ i₁ i₂ i₃ i j l)
    (hw : Admissible (8*r) W) (hz : Frame r 𝒵)
    (ht : 0 < t) (htr : t ≤ 8*r) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L)
    (hg : ∀ k, |g k| ≤ 1) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hβ : 0 < β) (ha : 0 < a) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hcost : price I d r t a β ≤ ε^2)
    (hr : extent 1*r ≤ 1/2) (hl : 1 ≤ r*L) (hn : Narrow r (bothAxes Q₀))
    (hB : 0 ≤ B) (hq : ∀ o, ∑ k, area (Q₀ o k) ≤ B*Ascent.width x z*volume L)
    (hm : 0 < m) (hf : Mirror.fee I d*(area f/volume L) ≤ m)
    (b : ℝ) (U : J → Site L → ℝ) (F : Bool × K → Site L → ℝ)
    (e₀ : E → Site L → ℝ) (c : K → Site L)
    (hF : Receiver.disjoint F) (hP : Receiver.inside δ F) (he₀ : Receiver.inside δ e₀)
    (hQ : ∀ o, Receiver.inside δ (Q₀ o)) (hU : Receiver.inside δ U)
    (hf' : ∀ k, δ ≤ height k → f k = 0) (ht₀ : t < δ)
    (hu : ‖ψ‖ = 1) (hf₀ : Mirror.fee I d*(area f/volume L) ≤ a) :
    let V := bank d x z i₀ i₁ i₂ i₃ F e₀ (Roving.grid 𝒵 Q₀) f (pow_pos p.pos 4) hm
    let A₁ := send d β b i j l W f g U ha i f
    let A₂ := send d β b i j l W f g U ha j g
    let χ := Roving.pad 𝒵 W r
    let V₀ := combine A₁ A₂ χ c V
    let T₀ := prime d x z i₀ i₁ i₂ i₃ F e₀ (Roving.grid 𝒵 Q₀) f (pow_pos p.pos 4) hm
    let T := Sill.give d i₀ (groups F) (carry A₁ V)
    (∀ o y, idle d (T o y)) ∧ (∀ o y v, ‖T o y v‖ ≤ 1*‖v‖) ∧
    (∀ y, Ray.aligned (fun o => T o y (record I d ψ))) ∧
    (∀ y k, idle d (V₀ y k)) ∧ (∀ y k, Relay.restricted δ d (V₀ y k)) ∧
    (∀ y v, ∑ k, ‖V₀ y k v‖^2 ≤ 4/x^4*‖v‖^2) ∧
    (∀ y v, ∑ k, ‖Relay.privateList d i₂ (byAxis K Q₀) V₀ y k v‖^2 ≤
      (4*Roving.cost I d B)/(x^2*z^2)*‖v‖^2) ∧
    Ray.quota d T ψ+x^4*Relay.energy d V₀ ψ ≤
      (1+ε)*outlay x z F e₀ (Roving.grid 𝒵 Q₀) ψ+(ε+ε^2)*volume L ∧
    (readout d T f f ψ-readout d T₀ f f ψ)^2 ≤
      (Spectral.mass ψ f+d*area f)*
        (a*volume L+β^2*Spectral.mass ψ g+b^2*∑ k, Spectral.mass ψ (U k)) := by
  intro V A₁ A₂ χ V₀ T₀ T
  have hx := pow_pos p.pos 4
  let Q := Roving.grid 𝒵 Q₀
  have hV : ∀ y k, idle d (V y k) :=
    idle_row (i:=i₀) (o:=i₁) (j:=i₂) (s:=x*z) (p:=F) (e:=e₀)
      (Q:=bothAxes Q) (ha:=hx) (U:=start d i₃ f hm) (idle_start d i₃ f hm)
  have hV' : ∀ y k, Relay.restricted δ d (V y k) :=
    restricted_row (i:=i₀) (o:=i₁) (j:=i₂) (s:=x*z) (ha:=hx)
      (p:=F) (e:=e₀) (Q:=bothAxes Q) (U:=start d i₃ f hm)
      hd hP he₀ (fun k => Roving.inside hQ 𝒵 k.1 k.2) (high_start hd i₃ hm hf')
  have hg' (k : Site L) (hk : δ ≤ height k) : g k = 0 :=
    by_contra fun h => ht₀.not_ge (hk.trans (mem_shell.mp (he k h)))
  have h₁ := send_idle d β b i j l W f g U ha i f
  have h₂ := send_idle d β b i j l W f g U ha j g
  have ha₁ := send_bound hp.extra hp.guard d β b W f g U ha
  have h₀ := prime_idle d x z i₀ i₁ i₂ i₃ F e₀ Q f hx hm
  have hmain : T = applyTo A₁ T₀ := by
    dsimp only [T,A₁,T₀]
    rw [hp.first.give,Sill.prime_eq]
  obtain ⟨hV₂,hrow,hout⟩ := forward p hd hp hw hz ht htr ht' hL hg he hβ ha hε hε' hcost hr hl hn hB hq hm hf b U F e₀ c
  rw [hmain]
  refine ⟨fun o y => (h₁ y).comp (h₀ o y),fun o y v => (ha₁ y _).trans
    (prime_bound hd hp.base hF hf e₀ Q hx hm z o y v),fun y => ?_,
    combine_idle h₁ h₂ hV χ c,combine_low (send_low hd hf' hg' hU hf' β b i j l W ha i)
      (send_low hd hf' hg' hU hg' β b i j l W ha j) hV' χ c,hrow,hout,
    cost hd hu hx hε hp.base hm hf ha₁ hV₂ F e₀ Q z,
    signal hd hw.2.1 hp.extra hp.guard ha hf₀ β b g U hu h₀
      (joint_norm hd hp.base hm hf F e₀ Q hx z)⟩
  exact aligned hp.first hd hF β b W f g U ha
    (seat d i₀ i₁ i₂ (x*z) F e₀ Q hx (start d i₃ f hm)) y _

end Escort
end Moat
