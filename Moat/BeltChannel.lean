module

public import Moat.BeltRemainder
public import Moat.RelayChannel

/-! # The explicit high channel with all radial-window hypotheses discharged
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Belt
open Moat.Chords Moat.Ascent Moat.Trio
variable {L N : ℕ} [NeZero L] {i j : Fin N} {k q : Site L}
    {x z ε δ β R b C : ℝ}

open Moat.Relay Moat.Mirror Moat.Spectral
variable {I J K H : Type} [Fintype I] [Nonempty I] [Fintype J] [Fintype K] [Fintype H]
    {ψ : Wave (Site L)} {Z : Finset (Site L)} {V : Site L → K → Op I (Site L)}
    {B : K → J → Site L → ℝ} {Q : H → Site L → ℝ} {W : Site L → K × J → ℝ}
    {r c a t η α A : ℝ} {u : Repulsion}


def expense (C r ε c R x z : ℝ) :=
  Relay.loss r (1+9*ε) c C x z + Orbit.highError C (3*R) C/z^39

def load (N : ℕ) (ε δ β : ℝ) (ψ : Wave (Site L)) :=
  Orbit.debit (slot (N:=N) ε δ β) (fee ε δ) ψ

def amount (z ε δ β R r : ℝ) (Z : Finset (Site L)) (i : I)
    (W : Site L → K × J → ℝ) (B : K → J → Site L → ℝ)
    (V : Site L → K → Op I (Site L)) (ψ : Wave (Site L)) :=
  Orbit.test r (Trio.smooth Z W) (privateList r i B V) (mask (count ε z) ε δ β R) ψ

theorem channel (s : Zone x z)
    (hr : 1 < r) (i : I) (hQ : common B Q) (hz : 0 < (Z.card:ℝ))
    (hC : 0 < C) (hc : 0 ≤ c) (he : 0 < ε) (he' : ε ≤ 1) (hR : 1 ≤ R)
    (hu : ∀ P, ∀ v ∈ Z, pairSum δ P * ∑ j, W (P+v) j ^ 2 ≤ c*z^4/2)
    (hv : ∀ y k, idle r (V y k))
    (hb : ∀ k, ∑ j, area (B k j) ≤ b * Ascent.width x z * volume L)
    (hf : ∀ y v, ∑ k, ‖V y k v‖^2 ≤ C/x^4*‖v‖^2)
    (hq : ∀ q, ∑ j, Q j q ^ 2 ≤ C) (hψ : State u N ψ)
    (hn : (N:ℝ) ≤ C*x^4*volume L)
    (hE : kinetic ψ ≤ C * x^10/z^2 * volume L)
    (hB : ∀ k j q, δ ≤ height q → B k j q = 0)
    (hV : ∀ y k, restricted δ r (V y k))
    (hT : ∀ y v, ∑ j, ‖privateList r i B V y j v‖^2 ≤ C*z^10/x^2*‖v‖^2)
    (hW : ∀ P, ∑ j, W P j ^ 2 ≤ C)
    (hD : ∀ P, W P ≠ 0 → pairSum δ P ≤ C*z^4)
    (hd : δ = Ascent.inner x z) (hd' : δ ≤ 1/20)
    (hs : ∀ v ∈ Z, gap v 0 ≤ δ) (hZ : volume L / Z.card ≤ C*z^12/x^4)
    (hk : (count ε z:ℝ) ≤ C*z^5) :
    Ascent.width x z * amount z ε δ β R r Z i W B V ψ ^ 2 ≤
      (r^2*(1+9*ε)*c*b*(x^4*Relay.energy r V ψ) + expense C r ε c R x z * volume L) *
        load (count ε z) ε δ β ψ := by
  have hp : 0 < δ := hd.symm ▸ Shear.inner_pos s
  refine Relay.channel (h:=raw ε δ β) (G:=Fin (count ε z)) (m:=slot ε δ β)
    (p:=fee ε δ) (S:=links ε δ R) (t:=1+9*ε) (R:=3*R) s hr i hQ hz hC hc
    (by positivity) hu hv hb hf hq hψ hn hE hB hV hT hW hD hd hd' hs hZ
    (by simpa only [Fintype.card_fin] using hk) ?_ (fun _ => rfl)
    (fun _ => positive he hp _) (fee_min he he' hp hR) (nonneg he hp _)
    (limited hp hd' _ _ _) (fun _ _ => high he he' hp hd')
    (fun _ _ => own he he' hp hd' hR) (fun _ _ => (links_good ..).2)
    (fun _ _ _ => related he he' hp hd') (symmetric ε δ R) (fun _ _ => budget he he' hp hd')
  exact fun _ _ => (raw_good he hp _ _ _).2

end Belt
end Moat
