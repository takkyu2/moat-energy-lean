module

public import Moat.OatSupport
public import Moat.LimeArc

/-! # Bounded exchange price on the short radial part of the transverse pair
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

omit [NeZero L] in
theorem stretch (hD : 1 ≤ D) (ht : 0 < t) (hh : t ≤ D*height u)
    (σ : ℝ) (P q : 𝑲) :
    propagator σ q (P-q) u ≤ D^2 * Trio.inverse t P q := by
  have hu : 0 < height u := pos_of_mul_pos_right (ht.trans_le hh)
    (zero_le_one.trans hD)
  have h₁ : 0 < max (σ^2) (sumSq q (P-q) u) :=
    lt_of_lt_of_le (by unfold sumSq; positivity) (le_max_right ..)
  have h₂ := pow_le_pow_left₀ ht.le hh 2
  rw [mul_pow] at h₂
  have hd := one_le_pow₀ hD (n:=2)
  rw [propagator,Trio.inverse]
  field_simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right (σ^2) (sumSq q (P-q) u))
    (sq_nonneg D))
  unfold sumSq
  linarith only [h₂,le_mul_of_one_le_left (sq_nonneg (height q)) hd,
    le_mul_of_one_le_left (sq_nonneg (height (P-q))) hd]

theorem small (hD : 1 ≤ D) (ht : 0 < t) (hu : height u ≤ t)
    (hh : t ≤ D*height u) (σ : ℝ) (P : 𝑲) :
    Lime.left σ t P u ≤ 4*D^2 * exchange t t P := by
  have hq : tax t u ≤ 4 := by
    have ha := height_nonneg u
    exact (pow_le_pow_left₀ (by positivity)
      ((div_le_iff₀ ht).mpr (by linarith only [hu] : t+height u ≤ 2*t)) 2).trans_eq
        (by norm_num)
  rw [Lime.left,exchange,←mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun q _ => ?_) (volume_pos L).le
  have ht' := Track.weight_pos t q
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hq ht') (stretch hD ht hh σ P q)
    (Lime.prop_pos ..) (by positivity)).trans_eq ?_
  ring

theorem arc (hα : 0 < α) (ht : 0 < t) (ht' : t ≤ α^2)
    (hL : 1 ≤ t*L) (hh : θ ≤ α/4) (h : Place α t θ o k u P) :
    exchange t t P ≤ 10^51/α*13 := by
  have hv := h.far.2 o
  have h₀ := hα.trans_le hv
  rw [←Lime.turn o,show turn o P = turn o (P+u)+turn o (-u) by
    rw [←turn_add,add_neg_cancel_right]]
  have he := exchange_le h₀ ht hL (ht'.trans (pow_le_pow_left₀ hα.le hv 2))
    ((turn_height o (P+u)).trans_le h.joint.1)
    ((turn_height o (-u)).trans_le ((Offset.height_neg u).trans_le h.far.1))
    (h.joint.2.trans (hh.trans (by linarith only [hv] : α/4 ≤ jac o u/4)))
    (Sill.jac_neg o u) ht hL
  rw [max_self,div_self ht.ne',log_one,mul_zero,add_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
    (by positivity) hα hv) (by norm_num))

end Oat
end Moat
