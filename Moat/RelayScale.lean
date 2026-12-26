module

public import Moat.RelayTotal
public import Moat.RelayBlur
public import Moat.OrbitScale

/-! # The sharp low-creation cost and its uniform error at dilute scales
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


def loss (r t c C x z : ℝ) := r*t*c*C^3*x^2*z^2

theorem eventually_small (r t c C : ℝ) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → loss r t c C x z ≤ ε := by
  filter_upwards [eventually_price (a:=r*t*c*C^3) hε] with z h x s
  have hx := s.pos
  have hz := s.zpos
  rw [loss]
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ x^2*z^2),
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hx.le (s.use (by decide : 3 ≤ 100))).trans s.tiny) hε.le]

theorem scaled {N : ℕ} {u : Repulsion} (s : Zone x z)
    (hr : 1 < r) (i : I) (h : common B Q) (hz : 0 < (Z.card:ℝ))
    (hC : 0 < C) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hu : ∀ P, ∀ v ∈ Z, pairSum δ P * ∑ j, W (P+v) j ^ 2 ≤ c*z^4/2)
    (hv : ∀ y k, idle r (V y k))
    (hb : ∀ k, ∑ j, area (B k j) ≤ b * Ascent.width x z * volume L)
    (hf : ∀ y v, ∑ k, ‖V y k v‖^2 ≤ C/x^4*‖v‖^2)
    (hq : ∀ q, ∑ j, Q j q ^ 2 ≤ C) (hψ : State u N ψ)
    (hn : (N:ℝ) ≤ C*x^4*volume L) :
    Ascent.width x z * (2*r*t *
      fuel δ r (Trio.smooth Z W) (reduce r (privateList r i B V)) ψ) ≤
      r^2*t*c*b*(x^4*energy r V ψ) + loss r t c C x z * volume L := by
  have hr' := zero_lt_one.trans hr
  have hx := s.pos
  have hw := s.width_pos
  have hz' := s.zpos
  have he := total hr i h (weighted hz hu) (by positivity) hv hb hf (by positivity) hq hψ
  have hg : c*z^4/2 * (C/x^4 * (C*N) + r*(b*Ascent.width x z)*energy r V ψ) ≤
      c*z^4/2 * (C/x^4 * (C*(C*x^4*volume L)) + r*(b*Ascent.width x z)*energy r V ψ) := by
    gcongr
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he.trans hg)
    (by positivity)) hw.le).trans_eq ?_
  rw [Ascent.width,loss]
  field_simp
  ring

end Relay
end Moat
