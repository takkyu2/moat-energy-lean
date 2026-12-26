module

public import Moat.RelayScale
public import Moat.OrbitKinetic

/-! # High two-particle transfer at the sharp scale, before the geometric input
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Relay
open Moat.Mirror
variable {X I : Type} [Fintype X] [Fintype I] [Nonempty I] {r : ℝ}

open Moat.Chords Moat.Spectral
variable {L : ℕ} [NeZero L] {J K : Type} [Fintype J] [Fintype K] {i : I}
    {δ a b d D M : ℝ} {f : Site L → ℝ} {ψ : Wave (Site L)}
    {U : Site L → J → ℝ} {T : Site L → J → Op I (Site L)}
    {V : Site L → K → Op I (Site L)}

variable {B : K → J → Site L → ℝ}
    {H : Type} [Fintype H] {Q : H → Site L → ℝ}

open Moat.Trio Moat.Orbit Ascent Filter Topology
variable {W : Site L → K × J → ℝ}
    {Z : Finset (Site L)} {x z C c t ε : ℝ}


variable {G : Type} [Fintype G] {R : ℝ} {h m : G → Site L → ℝ}
    {p : G → ℝ} {S : G → G → ℝ}

theorem channel {N : ℕ} {u : Repulsion} (s : Zone x z)
    (hr : 1 < r) (i : I) (hQ : common B Q) (hz : 0 < (Z.card:ℝ))
    (hC : 0 < C) (hc : 0 ≤ c) (ht : 0 < t)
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
    (hk : (Fintype.card G:ℝ) ≤ C*z^5)
    (hh : ∀ i k, |h i k| ≤ 1) (he : ∀ i, m i = Trio.band δ (h i))
    (hp : ∀ i, 0 < p i) (hR : ∀ i, δ ≤ R*p i)
    (hm : ∀ i k, 0 ≤ m i k) (ht' : ∀ k, ∑ i, m i k ≤ 1)
    (ha : ∀ i k, m i k ≠ 0 → δ ≤ height k)
    (hg : ∀ i k, m i k ≠ 0 → height k ≤ R*p i)
    (hw : ∀ i j, |S i j| ≤ 1)
    (hl : ∀ i j k, S i j ≠ 0 → m j k ≠ 0 → height k ≤ R*p i)
    (hy : ∀ i j, S i j = S j i)
    (he' : ∀ i k, m i k ≠ 0 → δ^2 + height k^2 ≤ t*p i^2) :
    Ascent.width x z *
      (Orbit.test r (Trio.smooth Z W) (privateList r i B V) (Orbit.cover S m) ψ)^2 ≤
    (r^2*t*c*b*(x^4*energy r V ψ) +
      (loss r t c C x z + highError C R C/z^39)*volume L) * debit m p ψ := by
  have hx := s.pos
  have hz' := s.zpos
  have hδ : 0 < δ := by rw [hd,Ascent.inner]; positivity
  have hcmt := allowed hr i hB hV
  have hest := Orbit.estimate hr hcmt hz hs hδ hd' hh he hδ hp hR hm ht' ha hg hw hl
    hW hC.le (bound hr hT) (by positivity) hD (by positivity) hy ht he' ψ
  rw [unchanged hr] at hest
  refine (mul_le_mul_of_nonneg_left hest s.width_pos.le).trans ?_
  rw [←mul_assoc,mul_add,add_mul (loss r t c C x z),←add_assoc]
  apply mul_le_mul_of_nonneg_right _ (debit_nonneg hm _ ψ)
  refine add_le_add (scaled s hr i hQ hz hC hc ht.le hu hv hb hf hq hψ hn) ?_
  rw [hd]
  exact Orbit.scaled s hC hZ hk (by positivity) le_rfl hC.le (by positivity) le_rfl hE R

end Relay
end Moat
