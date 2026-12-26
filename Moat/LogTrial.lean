module

public import Moat.ShellCombine

/-! # Uniform constants for the logarithmic trial
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LogTrial

open Moat.Duet Moat.Contour
variable {B R N : ℕ} [NeZero B] {Q : Site B} {f : Site B → ℝ} {T : Kernel B}
    {Z C P L t w n a b d g y x v : ℝ}

open LogShell

def size (t w : ℝ) := t^4/w
def price (t w : ℝ) := t^4*w

def allowance (C : ℝ) (N : ℕ) := 1/phaseI + C/N

structure Fixed (b Z P C : ℝ) : Prop extends Constants b Z (2*log P) where
  aspect : 2^300 ≤ P
  huge : Z ≤ C
  smallPair : Z^2 ≤ C
  smallThree : 2880*Z^8*(2*log P) ≤ C
  absolute : 144*Z^8 ≤ C
  sharp : 5*penalty Z (2*log P) ≤ C
  high : 5*bending Z (2*log P) ≤ C
  main : 1/phaseI ≤ C

theorem choose : ∃ b Z P C : ℝ, Fixed b Z P C := by
  let P := (2:ℝ)^300
  have hl : 256 ≤ 2*log P := by
    rw [show P = (2:ℝ)^300 from rfl,log_pow]
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [log_inv] at hh
    norm_num at hh ⊢
    linarith
  obtain ⟨b,Z,c⟩ := choose_constants hl
  obtain ⟨C,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := ((eventually_ge_atTop Z).and
    ((eventually_ge_atTop (Z^2)).and ((eventually_ge_atTop (2880*Z^8*(2*log P))).and
    ((eventually_ge_atTop (144*Z^8)).and ((eventually_ge_atTop (5*penalty Z (2*log P))).and
    ((eventually_ge_atTop (5*bending Z (2*log P))).and (eventually_ge_atTop (1/phaseI)))))))).exists
  exact ⟨b,Z,P,C,c,le_rfl,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

namespace Fixed
variable (c : Fixed b Z P C)
include c

theorem bigC : 256 ≤ C := c.big.trans c.huge
theorem oneC : 1 ≤ C := c.one.trans c.huge
theorem posC : 0 < C := c.pos.trans_le c.huge
theorem log_pos : 0 < 2*log P := by linarith only [c.large]
theorem pbig : 2^40 ≤ P := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide)).trans c.aspect
theorem ppos : 0 < P := by linarith only [c.pbig]

theorem coefficients (hb : 4 ∣ B) (hN : 0 < N)
    (hw : 0 < w) (ht : 0 ≤ t) (ht' : t^2 = N*(2*log P)*w^2)
    (hmesh : 2*Atlas.step B*(Z*N^5) ≤ w)
    (hsmall : w*N^4 ≤ 1) (hend : Z^2*w*P^N ≤ 1/Z^4) :
    ∃ (f : Site B → ℝ) (T : Kernel B), (∀ p, f (-p) = f p) ∧ (∑ p, f p = t^2) ∧
      Full (Duet.tip B) T ∧
      first f ≤ C*N^4*size t w ∧ second T ≤ C*size t w/N ∧
      first (Moss.absolute T) ≤ C*(t^6/w^2) ∧ first (Duet.residual t f T) ≤ C*price t w/N ∧
      expense (Duet.tip B) f T ≤ price t w*allowance C N ∧
      expense (Duet.tip B) (push f) (lift (Duet.tip B) T) ≤ C*price t w/N := by
  obtain ⟨f,T,hf,hs,hu,h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
    combine c.toConstants hb c.pbig hN hw ht ht' hmesh hsmall hend
  have hz := c.pos
  have hl := c.log_pos
  have hd : 600*Z^8*(2*log P) ≤ C := by
    linarith only [c.smallThree,mul_pos (pow_pos hz 8) hl]
  refine ⟨f,T,hf,hs,hu,h₁.trans ?_,h₂.trans ?_,h₃.trans ?_,h₄.trans ?_,h₅.trans ?_,h₆.trans ?_⟩
  · rw [size];gcongr;exact c.smallPair
  · rw [size];gcongr;exact c.smallThree
  · gcongr;exact c.absolute
  · rw [price];gcongr
  · rw [price,allowance];gcongr;exact c.sharp
  · rw [price];gcongr;exact c.high

end Fixed

end LogTrial
end Moat
