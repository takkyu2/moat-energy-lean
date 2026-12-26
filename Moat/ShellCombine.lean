module

public import Moat.ShellSum

/-! # Normalized scattering data for all the quartic trial inputs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LogShell

open Moat.Weave Moat.Duet
variable {B N : ℕ} [NeZero B] {Q p q k : Site B} {A T : Kernel B}
    {f b : Site B → ℝ} {P H w x y t a d E : ℝ}

open Scatter Atlas Tube Contour
variable {Z L β K δ C ε r U h D W M F A₀ I : ℝ}

variable {b : ℝ}

theorem bending_pos (c : Constants b Z L) : 0 < bending Z L := by
  have := c.pos
  have := phaseI_pos
  have := penalty_pos c.large Z
  unfold bending
  positivity

theorem combine (c : Constants b Z (2*log P)) (hb : 4 ∣ B)
    (hP : 2^40 ≤ P) (hN : 0 < N) (hw : 0 < w) (ht : 0 ≤ t) (ht' : t^2 = N*(2*log P)*w^2)
    (hmesh : 2*Atlas.step B*(Z*N^5) ≤ w)
    (hsmall : w*N^4 ≤ 1) (hend : Z^2*w*P^N ≤ 1/Z^4) :
    ∃ (f : Site B → ℝ) (T : Kernel B), (∀ p, f (-p) = f p) ∧ (∑ p, f p = t^2) ∧
      Full (Duet.tip B) T ∧
      first f ≤ Z^2*N^4*(t^4/w) ∧
      second T ≤ (2880*Z^8*(2*log P))*(t^4/w)/N ∧
      first (Moss.absolute T) ≤ 144*Z^8*(t^6/w^2) ∧
      first (Duet.residual t f T) ≤ (600*Z^8*(2*log P))*(t^4*w)/N ∧
      expense (Duet.tip B) f T ≤ (t^4*w)*(1/phaseI + 5*penalty Z (2*log P)/N) ∧
      expense (Duet.tip B) (push f) (lift (Duet.tip B) T) ≤
        (5*bending Z (2*log P))*(t^4*w)/N := by
  choose F V hsym hmass hfull hloc hfirst hsecond habs hres hprice hbend using
    single c hb hP hw ht ht' hmesh hsmall hend
  have hz := c.pos
  have hp : 0 < (N:ℝ) := by positivity
  have hl : 0 < 2*log P := by linarith only [c.large]
  have h₀ : 1 ≤ P := by linarith only [hP]
  have h₁ := sq_pos_of_pos hz
  refine ⟨mean F,mix V,reflect hsym,measure hN hmass,full hfull,?_,?_,?_,?_,?_,?_⟩
  · exact (average_bound F).trans ((constant_sum hN hfirst).trans_eq (by ring))
  · rw [orthogonal h₀ h₁ hw hloc]
    refine (div_le_div_of_nonneg_right (inverse_sum (by positivity) hsecond)
      (sq_nonneg _)).trans_eq ?_
    rw [show t^6 = t^4*t^2 by ring,ht']
    field_simp; ring
  · exact (absolute V).trans ((constant_sum hN habs).trans_eq (by rw [absCap];ring))
  · rw [residual_mean]
    refine (weighted_bound _).trans ((div_le_div_of_nonneg_right
      (weight_sum (by positivity) hres) (sq_nonneg _)).trans_eq ?_)
    rw [show t^6 = t^4*t^2 by ring,ht']
    field_simp; ring
  · refine (convex h₀ h₁ hw hloc F).trans
      (principal_sum hN (by positivity) (penalty_pos c.large Z).le ?_)
    intro i
    convert hprice i using 1
    ring
  · rw [push_mean,lift_mix]
    have he := bending_pos c
    refine (convex h₀ h₁ hw (fun i => located_lift (hloc i)) (fun i => push (F i))).trans ?_
    refine (div_le_div_of_nonneg_right (inverse_sum (by positivity) hbend)
      (sq_nonneg _)).trans_eq ?_
    field_simp

end LogShell
end Moat
