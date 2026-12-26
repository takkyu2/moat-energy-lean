module

public import Moat.CrestEscape

/-! # Uniform localization in large boxes at small density
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Crest
open Moat.Chords Moat.Side Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v D : ℝ}
open Moat.Spectral Moat.Localized Moat.Dual
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R : Finset (Site L)}
    {a b c e r h : ℝ}
open Moat.Ascent
variable {x z C H δ θ m : ℝ}
theorem valid (hH : 1 ≤ H) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z →
    (angular δ x z) ≤ 1/1000 ∧ 100000000*(depth H x z) ≤ (angular δ x z)^2 ∧ 2*x^4 ≤ (depth H x z) := by
  filter_upwards [eventually_ge_atTop (1000:ℝ),
    eventually_price (a:=100000000*H) (pow_pos hd 2)] with z hz he x p
  have hx := p.pos
  have hp := p.zpos
  have hu : x*z^2 ≤ 1 := p.use (by decide)
  have hi : 1000*(x*z) ≤ 1 := le_trans (by
    linarith only [mul_le_mul_of_nonneg_right hz (mul_pos hx hp).le]) hu
  have hh := zero_lt_one.trans_le hH
  refine ⟨?_,?_,?_⟩
  · rw [angular,mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) hd').trans (by linarith)
  · have ha : 100000000*H*x ≤ δ^2*z^3 :=
      (mul_le_of_le_one_right (by positivity) p.tiny).trans
        (he.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ p.one (by decide)) (sq_nonneg _)))
    rw [depth,angular]
    field_simp
    linarith only [ha]
  rw [depth]
  field_simp
  linarith only [hi,hH,mul_pos hx hp]

theorem finite (hc : 0 < C) (hm : 0 < m) (hH : 1 ≤ H) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hf : fixedPart δ C H ≤ m/2) :
    ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → ∀ L : ℕ, ∀ [NeZero L], 1 ≤ (depth H x z)*L →
      ∀ N (ψ : Wave (Site L)), State .hard N ψ → (N:ℝ) ≤ 2*x^4*(volume L) →
      kinetic ψ ≤ C^2*(x^10/z^2)*(volume L) →
      (N:ℝ) ≤ occ ψ (edges L (16*(angular δ x z)^2) (depth H x z)) + m*x^4*(volume L) := by
  filter_upwards [valid hH hd hd',eventually_price (a:=restPart δ C H) (half_pos hm)]
    with z hz he x p L _ hL N ψ hψ hn hk
  obtain ⟨hd₀,ht,hn'⟩ := hz x p
  have hv := volume_pos L
  refine (concentration hψ (width_pos p hd) hd₀ (depth_pos p hH) ht hL
    (hn.trans (mul_le_mul_of_nonneg_right hn' hv.le))).trans (add_le_add le_rfl ?_)
  refine (escape_price p hH hd hd' hc hn hk).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [hf,(div_le_iff₀ p.zpos).mpr he]) (by positivity)) hv.le

end Crest
end Moat
