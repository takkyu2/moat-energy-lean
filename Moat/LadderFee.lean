module

public import Moat.SpokeScale
public import Moat.FanReduction

/-! # Summing a change of radial width at the price of the smallest width
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ladder
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan

variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}


def fee (L : ℕ) (p A B t : ℝ) := A*(√(p*volume L)/√t+B/t)

theorem fee_pos (L : ℕ) (r : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 < t) :
    0 ≤ fee L r A B t := by unfold fee;positivity

theorem halve (L : ℕ) (r : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 < t) :
    2*fee L r A B (4*t) ≤ fee L r A B t := by
  rw [fee,fee,Side.sqrt_next ht,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [mul_add,show 2*(√(r*volume L)/(2*√t))=√(r*volume L)/√t by ring]
  refine add_le_add le_rfl ?_
  field_simp
  linarith

theorem series (hr : 0 < r) (hrt : r ≤ t)
    {L : ℕ} {U : ℝ → ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (w : ℝ)
    (hstep : ∀ u v, r ≤ u → u ≤ v → v ≤ 4*u → v ≤ t →
      |U v-U u| ≤ C*fee L w A B u) :
    |U t-U r| ≤ 2*C*fee L w A B r := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (t/r) (by norm_num : (1:ℝ) < 4)
  rw [div_lt_iff₀ hr] at hj
  induction j generalizing r with
  | zero =>
    rw [pow_zero,one_mul] at hj
    exact False.elim (not_lt_of_ge hrt hj)
  | succ j ih =>
    rcases le_total t (4*r) with he|he
    · exact (hstep r t le_rfl hrt he le_rfl).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hc]) (fee_pos _ _ ha hb hr))
    rw [pow_succ,mul_assoc] at hj
    have h₁ := ih (by positivity : 0 < 4*r) he
      (fun u v h => hstep u v ((show r ≤ 4*r by linarith only [hr]).trans h)) hj
    have h₂ := hstep r (4*r) le_rfl (by linarith only [hr]) le_rfl he
    refine (abs_sub_le _ (U (4*r)) _).trans ?_
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (halve L w ha hb hr) hc]

theorem root (L : ℕ) [NeZero L] (hr : 0 < r) (ht : 0 < t) (hw : 0 < w) (he : w ≤ 4*t) :
    √(r*w*volume L) ≤ 2*(√(r*volume L)*√t) := by
  have hv := volume_pos L
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity),mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt ht.le]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ r*volume L by positivity)]

theorem convert (hr : 0 < r) (ht : 0 < t) (hw : 0 < w) (he : w ≤ 4*t)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hn : √C ≤ B) :
    Relay.rankFee L r w C*(A/t) ≤ 2*fee L r A B t := by
  rw [Relay.rankFee]
  refine (mul_le_mul_of_nonneg_right (add_le_add (root L hr ht hw he) hn)
    (by positivity : 0 ≤ A/t)).trans ?_
  rw [fee,add_mul,mul_left_comm (2:ℝ) A]
  have hx : 2*(√(r*volume L)*√t)*(A/t) = A*(2*(√(r*volume L)/√t)) := by
    field_simp;rw [sq_sqrt ht.le];ring
  rw [hx]
  field_simp
  linarith only [show 0 ≤ A*√t*B by positivity]

end Ladder
end Moat
