module

public import Moat.AxialTotal

/-! # The two auxiliary contributions to the trial record vanish on different scales
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Beacon
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ascent Moat.Pane
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Axial Moat.Receiver Moat.Mirror
variable {x z H δ w m β u c b : ℝ} {N : ℕ} {ψ : Wave (Site L)} {Z : Finset (Site L)}
    {Q : Bool → J → Site L → ℝ} {e : Bool → Site L → ℝ}
    {θ : ℝ} {I : Type} [Fintype I] [Nonempty I] {i₀ i₁ i₂ i₃ : I}
def startCost : ℝ := 20000000^4
def farCost (b : ℝ) := (1+Axial.fee b)*startCost

theorem start_one : 1 ≤ startCost := one_le_pow₀ (by norm_num)

theorem far_one (b : ℝ) : 1 ≤ farCost b :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by unfold Axial.fee;positivity)) start_one

theorem start_small (C β : ℝ) (hm : 0 < m) :
    ∀ᶠ H : ℝ in atTop, 1 ≤ H ∧ startCost*(2*β^2)*(C^2/H^2) ≤ m := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_price (a:=startCost*(2*β^2)*C^2) hm] with H hH he
  have hh := zero_lt_one.trans_le hH
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  exact ⟨hH,he.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hH (by decide)) hm.le)⟩

theorem far_small (b A : ℝ) (hm : 0 < m) :
    ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → farCost b*(x*z)^2*(2*A) ≤ m := by
  filter_upwards [eventually_price (a:=farCost b*(2*|A|)) hm] with z he x p
  have hf := zero_lt_one.trans_le (far_one b)
  have hx := p.pos
  have hz := p.zpos
  have ha := p.square (by decide : 3 ≤ 100)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self A)
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ farCost b*(x*z)^2)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (x*z)),
    mul_le_mul_of_nonneg_left ha hm.le]

theorem leakage (p : Zone x z) (hH : 1 ≤ H) (hc : startCost*(2*β^2)*(C^2/H^2) ≤ m)
    (hu : Crest.depth H x z ≤ u) (hk : kinetic ψ ≤ C^2*(x^10/z^2)*volume L)
    (θ : ℝ) :
    startCost * ∑ o, Spectral.mass ψ (scarf θ (Crest.depth H x z) u β o) ≤ m*x^4*volume L := by
  have hp := zero_lt_one.trans_le start_one
  refine (mul_le_mul_of_nonneg_left
    ((shell_sum hu (Crest.depth_pos p hH) β θ ψ).trans (mul_le_mul_of_nonneg_left
      (Crest.radial p hH hk) (by positivity))) hp.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg (pow_nonneg p.pos.le 4)
    (volume_pos L).le)]

theorem remote (h : State .hard N ψ) (ha : 0 ≤ A) (hn : (N:ℝ) ≤ 2*x^4*volume L)
    (hf : ∀ o k, ∑ j, (Q o j k)^2 ≤ A/2)
    (hc : farCost b*(x*z)^2*(2*A) ≤ m) :
    farCost b*(x*z)^2*(∑ j, Spectral.mass ψ (bothAxes Q j)) ≤ m*x^4*volume L := by
  have hp := zero_lt_one.trans_le (far_one b)
  refine (mul_le_mul_of_nonneg_left ((list_total h hf).trans
    (mul_le_mul_of_nonneg_left hn ha)) (by positivity : 0 ≤ farCost b*(x*z)^2)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg (x^2))
    (volume_pos L).le)]

end Beacon
end Moat
