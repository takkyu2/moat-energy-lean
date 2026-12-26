module

public import Moat.OatArc
public import Moat.GinkgoResult
public import Moat.BalsaUniform

/-! # Separating the logarithmic four-leg row from its bounded remainder
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Oat
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Spectral
variable {L : ℕ} [NeZero L] {k u v m P z l j K p q : Site L} {o : Bool}
    {C D w t r a b h θ δ τ x α B σ H R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Site L → E} {T : Site L → Site L → Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

open Moat.Fennel Moat.PairLog
variable {Q : Site L → Site L × Axial.Label L → E}
    {U : Site L → Site L → Site L → E} {p₀ : ℝ}
local notation "𝑺" => (edges L (16*e^2) d)
local notation "𝜶" => (1/(2*C))
local notation "𝑩" => (R*w)
local notation "𝑻" => (16*(R*w))
local notation "𝑷" => (Aster.window Z (R*w) θ o)
local notation "𝓞" => (Fennel.output a μ W F 𝑷 Q)

local notation "𝑯" => (32*R*C)
local notation "𝑺₀" => Ribbon.Scale x L (p₀^6) (1/p₀) w

def overlap (C R : ℝ) :=
  4*(32*R*C)^2 * (10^51/(1/(2*C))*13)

def rest (C R p a : ℝ) := |Balsa.bound p| + 64*overlap C R + 9*a

theorem leading (h : 𝑺₀) (hp : 0 < p₀) (hp' : p₀ ≤ 1)
    (hσ : 0 < σ) (hσ' : σ ≤ height u)
    (hu : Loam.cut p₀ w u) (hz : height (P+u) ≤ x^360) (hj : jac o (P+u) ≤ x^360) :
    Lime.direct σ P u ≤ Lime.rate w (jac o u) + |Balsa.bound p₀| := by
  obtain ⟨i,hi⟩ := Balsa.signed o (P+u)
  have he := Balsa.close h.toSmall ((Balsa.spin_height o i _).trans_le hz)
    ((Balsa.spin_jac o i _).trans_le hj) hi
  have hh := Balsa.bounded h hp hp' (Balsa.spin_cut o i hu) he
  rw [Balsa.rotate,add_sub_cancel_right] at hh
  rw [Lime.direct_bare (pow_le_pow_left₀ hσ.le hσ' 2)]
  linarith only [abs_le.mp hh,le_abs_self (Balsa.bound p₀)]

theorem overlap_le (hc : 1 ≤ C) (hr : 1 ≤ R) (hw : 0 < w)
    (hu : w/(2*C) ≤ height u) (ht : 𝑻 ≤ 𝜶^2)
    (hL : 1 ≤ 𝑻*L) (hh : 3*θ ≤ 𝜶/4) (h : Place 𝜶 𝑻 (3*θ) o k u P) (σ : ℝ) :
    Lime.left σ 𝑻 P u ≤ overlap C R := by
  have hp := zero_lt_one.trans_le hc
  have hq := zero_lt_one.trans_le hr
  have hd : 1 ≤ 𝑯 := by linarith only [one_le_mul_of_one_le_of_one_le hr hc]
  have he : 𝑻 ≤ 𝑯*height u := by
    have h₁ := (div_le_iff₀ (by positivity : 0 < 2*C)).mp hu
    linarith only [mul_le_mul_of_nonneg_left h₁ hq.le]
  exact (small hd (by positivity) h.far.1 he σ P).trans
    (mul_le_mul_of_nonneg_left (arc (by positivity) (by positivity) ht hL hh h)
      (by positivity))

theorem row (h : 𝑺₀) (hp : 0 < p₀) (hp' : p₀ ≤ 1)
    (hC : 1 ≤ C) (hR : 1 ≤ R) (ha : p₀^6 ≤ 𝜶) (hr : 16*R ≤ 1/p₀)
    (hσ : 0 < σ) (hσ' : σ ≤ w/(2*C))
    (ht : 𝑻 ≤ 𝜶^2) (hL : 1 ≤ 𝑻*L) (hh : 3*θ ≤ 𝜶/4)
    (he : 𝑻 ≤ x^360) (hj : 3*θ ≤ x^360)
    (hf : Place 𝜶 𝑻 (3*θ) o k u P) (hu : w/(2*C) ≤ height u) (a : ℝ) :
    Ginkgo.row a σ 𝑻 P u ≤ Lime.rate w (jac o u) + rest C R p₀ a := by
  have h₁ : Loam.cut p₀ w u :=
    ⟨⟨fun i => ha.trans (hf.far.2 i),hf.far.1.trans
      (by linarith only [mul_le_mul_of_nonneg_right hr h.width.le])⟩,
     (mul_le_mul_of_nonneg_right ha h.width.le).trans ((by ring : 𝜶*w = w/(2*C)).trans_le hu)⟩
  have h₂ := leading h hp hp' hσ (hσ'.trans hu) h₁ (hf.joint.1.trans he)
    (hf.joint.2.trans hj)
  have h₃ := overlap_le hC hR h.width hu ht hL hh hf σ
  unfold Ginkgo.row rest
  linarith only [h₂,h₃]

end Oat
end Moat
