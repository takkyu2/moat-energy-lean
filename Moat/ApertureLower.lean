module

public import Moat.ApertureBound
public import Moat.BoxTransfer

/-! # A thermodynamic energy lower bound from the three-particle exchange
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Sight
open Moat.Side Moat.Across Moat.Spectral Moat.Power
variable {x d : ℝ} {L : ℕ} [NeZero L] {N j : ℕ} {ψ : Wave (Site L)}


theorem hard_excludes (hψ : State .hard N ψ) (h : Small x)
    (hn : (N:ℝ) = x^3600*volume L) (hL : 1 ≤ x^3600*L) :
    x^10020*volume L < kinetic ψ := by
  by_contra! ht
  have hx := h.1
  have hv := volume_pos L
  have hq := h.mono (by decide : 3204 ≤ 3600)
  have hd : 32*x^794 ≤ x^792 := h.drop (by decide) (by norm_num) (by norm_num)
  have hd' : x^792 ≤ 1/8000 := by
    linarith only [h.mono (by decide : 1 ≤ 792),h.2,hx,pow_one x]
  have hr : x^2810 ≤ 16*(x^794)^2 := by
    rw [←pow_mul]
    exact (h.mono (by decide : 794*2 ≤ 2810)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hq' : 100000000*x^3204 ≤ (x^794)^2 := by
    rw [←pow_mul]
    exact h.drop (by decide) (by norm_num) (by norm_num)
  have ha : 1000000*x^792*x^2810*volume L ≤ N := by
    rw [hn,mul_assoc _ (x^792),←pow_add]
    exact mul_le_mul_of_nonneg_right (h.drop (by decide) (by norm_num) (by norm_num)) hv.le
  have hb : 1 ≤ 1/x^396 := (one_le_div (by positivity)).mpr (pow_le_one₀ hx.le h.one)
  have hbr : x^2810 ≤ (1/x^396)^2*x^792*x^2810 := by
    field_simp
    norm_num
  obtain ⟨j,hj,hj',hj''⟩ := Refined.reach h 3204 (by decide)
  apply not_le.mpr (impossible h hn ht hj'')
  exact Aperture.estimate hψ (by positivity) hd hd' (by positivity) (h.mono (by decide))
    (h.mono (by decide)) hr hq'
    (hL.trans (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)))
    (hn.trans_le (mul_le_mul_of_nonneg_right hq hv.le)) ha hb hbr j hj hj'

end Sight

theorem lower_167 {γ n : ℝ} (hγ : 0 < γ) (u : Repulsion) (hn : 0 < n)
    (hn' : n < 1/2) (hs : 10000000000000000 * BoxTransfer.root 3600 n < 1) :
    γ * n ^ (167/60 : ℝ) / (1+54*u.inverse) ≤ energy γ u n :=
  BoxTransfer.lower (k:=10020) (by decide : 0 < 3600) (by norm_num)
    Sight.hard_excludes hγ u hn hn' hs

theorem bounds_167 : Spec.PolynomialBounds (167/60) :=
  BoxTransfer.both (k:=10020) (by decide : 0 < 3600) (by norm_num) Sight.hard_excludes

end Moat
