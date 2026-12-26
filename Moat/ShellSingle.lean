module

public import Moat.ShellScale

/-! # Existence of the pair and trimer on every logarithmic window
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

theorem single (c : Constants b Z (2*log P)) (hb : 4 ∣ B)
    (hP : 2^40 ≤ P) (hw : 0 < w) (ht : 0 ≤ t) (ht' : t^2 = N*(2*log P)*w^2)
    (hmesh : 2*Atlas.step B*(Z*N^5) ≤ w)
    (hsmall : w*N^4 ≤ 1) (hend : Z^2*w*P^N ≤ 1/Z^4)
    (i : Fin N) :
    ∃ (f : Site B → ℝ) (T : Kernel B), (∀ p, f (-p) = f p) ∧ (∑ p, f p = t^2) ∧
      Full (Duet.tip B) T ∧
      located (Duet.tip B) (lower P (Z^2) w i) (upper P (Z^2) w i) T ∧
      first f ≤ t^4*(Z^2*N^4/w) ∧
      second T ≤ (576*Z^8 * (t^6/w^3))/depth i^2 ∧
      first (Moss.absolute T) ≤ 144*absCap Z w*t^6 ∧
      first (Duet.residual t f T) ≤ (24*Z^8*(t^6/w))/depth i^2 ∧
      joint (Duet.tip B) N f T ≤
        (N*t^4*w)*(1/phaseI + penalty Z (2*log P)/depth i) ∧
      joint (Duet.tip B) N (push f) (lift (Duet.tip B) T) ≤
        (bending Z (2*log P) * (N*t^4*w))/depth i^2 := by
  have hz := c.pos
  have hZ := sq_pos_of_pos hz
  have hx := depth_one i
  have hx' := depth_pos i
  have hp : 0 < P := by linarith
  have hn := depth_cap i
  have ha := scalar_lower c hx hw (inner_bound hP hZ hw i)
  have hd := outer_bound hP hZ hw hend i
  have hu : 0 < upper P (Z^2) w i := by unfold upper start;positivity
  have hc := slope_ge c.one hx
  have hc' := zero_lt_one.trans_le hc
  obtain ⟨s,s',sc⟩ := frames c hb hx hc (c.spread hx) hw (mesh c.one hx hn hmesh)
    ha.2 (span hP hZ hw i) (scalar_upper c hx hd hu)
  have h₀ := pow_le_pow_left₀ hx'.le hn 4
  obtain ⟨hF,hm⟩ := prices c hx hw ha.1
  obtain ⟨h₁,h₂,h₃⟩ := abs_dominates c hx hw ha.1
    ((mul_le_mul_of_nonneg_left h₀ hw.le).trans hsmall)
  have hL := logarithm hP hZ hw (by linarith only [c.large]) i
  obtain ⟨f,T,hf,hs,hT,hq,hf₀,hT₀,hA,hR,hG,hB⟩ := tubes s s' sc (ratio_ge hx)
    (cut_rate hx) (c.charts _ hx) hL (c.budget hx) ht ht'
    (mul_div_cancel₀ _ hc'.ne').le hF hm h₁ h₂ h₃
  have he := hG.trans (cost c.one hx hw ht')
  refine ⟨f,T,hf,hs,hT,hq,hf₀.trans ?_,hT₀.trans (size c.one hx hw ha.1 t),hA,
    hR.trans (defect hx hw Z t),he,hB.trans (bend_bound c.one hx hw c.large hd hu he)⟩
  unfold lowCap
  gcongr

end LogShell
end Moat
