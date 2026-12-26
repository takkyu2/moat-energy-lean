module

public import Moat.GrovePair
public import Moat.GroveList

/-! # High parts of exchanged transverse pairs have only logarithmic cost
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Grove

open Moat.Skein Moat.Chords Moat.Mirror Moat.Spectral
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
  {a b d t r B C D σ α R e : ℝ} {ψ : Wave (Site L)} {S : Finset (Site L)}
  {P k p q : Site L} {V : J → Mirror.Test I L}
  {A : Symbol L J} {F : Site L → Site L → Wave (Space I (Site L))}
  {U : Input L J (Wave (Space I (Site L)))}
local notation "𝑉" => volume L
local notation "𝑯" => Aegis.main I r S

open Moat.Record
variable {G : ℝ} {M : Site L → Site L → J → ℝ}
  {f : Site L → ℝ} {H : J → Site L → ℝ}
local notation "𝑼" => Stem.input r V ψ

open Moat.Tray Moat.Compass Moat.Shear
local notation "𝜂" => (e*α/10^9)
local notation "𝑨" => tensor f H
local notation "𝜙" => (fun x : Index L => M (first x) (kp x))

def cost (α σ : ℝ) := budget 6 α σ (4^6*(1*1))

theorem part (h : Mesh L 6 d e α t R σ) (hp : patch α 𝜂 t M)
    (hb : ∀ k p, M k p ≠ 0 → p ∉ S) (hc : ∀ k p, M k p ≠ 0 → σ^2 ≤ pairSq k p)
    (hm : ∀ x, At d (Ball (4^6*(1*1))) 6 𝜙 x) (hr : 1 < r) (hl : 1 ≤ d*L)
    (hψ : ‖ψ‖ = 1) (hG : 0 ≤ G) (hi : ∀ j y, idle r (V j y))
    (hV : ∀ y v, ∑ j, ‖V j y v‖^2 ≤ G*‖v‖^2) :
    |Skein.direct r (output σ M 𝑼) ψ| ≤
      √(normCost r (cost α σ) G d S ψ)*√(Moat.kinetic ψ) :=
  list hr h.step_pos hl (Grove.regular h hp hc (by positivity) hm) (built σ M 𝑼)
    (outside σ 𝑼 hb) hψ hG hi hV

theorem signal (h : Mesh L 6 d e α t R σ)
    (hp : ∀ k p j, f k ≠ 0 → H j p ≠ 0 →
      (∃ o, Compass.Pair α 𝜂 t o (k+p) k p) ∧ k ∉ S ∧ p ∉ S ∧ σ^2 ≤ pairSq k p)
    (hf : Soft d 1 6 f) (hH : Coeff d 1 6 (fun k j => H j k))
    (hr : 1 < r) (hl : 1 ≤ d*L) (hψ : ‖ψ‖ = 1) (hG : 0 ≤ G) (hi : ∀ j y, idle r (V j y))
    (hV : ∀ y v, ∑ j, ‖V j y v‖^2 ≤ G*‖v‖^2) :
    |response r V ψ f H| ≤
      2*(√(normCost r (cost α σ) G d S ψ)*√(Moat.kinetic ψ)) := by
  have he (k p : Site L) (hm : 𝑨 k p ≠ 0) :
      (∃ o, Compass.Pair α 𝜂 t o (k+p) k p) ∧ k ∉ S ∧ p ∉ S ∧ σ^2 ≤ pairSq k p := by
    obtain ⟨hk,j,hj⟩ := nonzero hm
    exact hp _ _ _ hk hj
  have hw : patch α 𝜂 t 𝑨 := by
    intro k p hm
    obtain ⟨o,ho⟩ := (he _ _ hm).1
    exact ⟨o,k,p,ho⟩
  have hx : patch α 𝜂 t (flip 𝑨) := by
    intro k p hm
    rw [add_comm]
    exact hw p k hm
  have hs (k p : Site L) (hm : 𝑨 k p ≠ 0) := (he _ _ hm).2.2.2
  rw [←both h.pos hs,two_mul]
  refine (abs_add_le ..).trans (add_le_add
    (part h hw (fun k p hm => (he k p hm).2.2.1) hs ?_ hr hl hψ hG hi hV)
    (part h hx (fun k p hm => (he p k hm).2.1) ?_ ?_ hr hl hψ hG hi hV))
  · exact fun x => (hf _ (first_path L) x).factor (hH _ (paths L).2.1 x)
  · intro k p hm
    rw [pairSq,add_comm]
    exact hs p k hm
  exact fun x => (hf _ (paths L).2.1 x).factor (hH _ (first_path L) x)

end Grove
end Moat
