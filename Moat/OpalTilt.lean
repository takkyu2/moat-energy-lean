module

public import Moat.OpalArc

/-! # The anchored prices differ by one uniformly over the second arc
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Opal
open Moat.Chords Moat.Shear Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k p P q : Site L}
    {w t r η θ α B a b x y u v d δ : ℝ}
local notation "𝑉" => volume L
local notation "𝒔" => Chords.s (L:=L)
local notation "𝒄" => Chords.c (L:=L)
local notation "𝒈" => Tariff.band (L:=L)


open Moat.Coral Moat.Fiber Moat.Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : Skein.Input L Bool E} {μ σ : Site L → ℝ} {H : Bool → Site L → ℝ}

omit [NeZero L] in
theorem angles (hk : separated P k) :
    (∀ o, 1/2 ≤ jac o k ∧ jac o k ≤ 1) ∧ 1/10 ≤ jac true k - jac false k := by
  have h₁ := abs_le.mp hk.1.1
  have h₂ := abs_le.mp hk.2.1
  have hx : 9/10 ≤ |𝒔 k.1| := by
    nlinarith only [h₁.1,h₁.2,cs k.1,sq_abs (𝒔 k.1),abs_nonneg (𝒔 k.1)]
  have hy : 1/2 ≤ |𝒔 k.2| ∧ |𝒔 k.2| ≤ 4/5 := by
    constructor <;> nlinarith only [h₂.1,h₂.2,cs k.2,sq_abs (𝒔 k.2),abs_nonneg (𝒔 k.2)]
  refine ⟨?_,show 1/10 ≤ |𝒔 k.1|-|𝒔 k.2| by linarith only [hx,hy.2]⟩
  intro o
  cases o
  · exact ⟨hy.1,hy.2.trans (by norm_num)⟩
  exact ⟨show 1/2 ≤ |𝒔 k.1| by linarith only [hx],s_range k.1⟩

def rate (k : Site L) (o : Bool) := 4*π*jac o k

omit [NeZero L] in
theorem rates (hk : separated P k) :
    (∀ o, 0 ≤ rate k o ∧ rate k o ≤ 16) ∧ 1 ≤ rate k true-rate k false := by
  obtain ⟨hh,hd⟩ := angles hk
  constructor
  · intro i
    unfold rate
    have hi : 0 ≤ jac i k := le_trans (by norm_num) (hh i).1
    exact ⟨by positivity,(mul_le_of_le_one_right (by positivity : 0 ≤ 4*π) (hh i).2).trans
      (by linarith only [pi_lt_four])⟩
  rw [rate,rate,←mul_sub]
  linarith only [mul_le_mul_of_nonneg_left hd pi_pos.le,pi_gt_three]

theorem advance (hc : 1/4 ≤ 𝒄 i) (hs : 1/2 ≤ |𝒔 i|) (h : 𝒔 j * 𝒔 i ≤ 0) :
    stepDist j 0/4 ≤ 𝒄 i - 𝒄 (j-i) := by
  have hc' := (abs_le.mp (c_range j)).2
  have he := mul_le_mul_of_nonneg_left hs (abs_nonneg (𝒔 j))
  rw [← abs_mul,abs_of_nonpos h] at he
  rw [stepDist,show 𝒄 0 = 1 by simp [Chords.c,angle],
    show 𝒔 0 = 0 by simp [Chords.s,angle],sub_zero,abs_of_nonpos (sub_nonpos.mpr hc'),
    sub_eq_add_neg j i,(trig_sum _ _).1,neg_cos,FarSplit.sine_neg]
  linarith only [he,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hc'),hc',abs_nonneg (𝒔 j)]

theorem offsets (hk : separated P k) :
    gap P 0/4 ≤ 𝒈 k - 𝒈 (P-k) := by
  change (stepDist P.1 0 + stepDist P.2 0)/4 ≤
    𝒄 k.1 + 𝒄 k.2 - 1 - (𝒄 (P.1-k.1) + 𝒄 (P.2-k.2) - 1)
  have h₁ : 1/4 ≤ 𝒄 k.1 := by linarith only [(abs_le.mp hk.1.1).1]
  have h₂ : 1/4 ≤ 𝒄 k.2 := by linarith only [(abs_le.mp hk.2.1).1]
  linarith only [advance h₁ ((angles hk).1 true).1 hk.1.2,
    advance h₂ ((angles hk).1 false).1 hk.2.2]

end Opal
end Moat
