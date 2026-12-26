module

public import Moat.LogTrialMotion

/-! # Reduction of the hard-core upper bound to scalar box and ramp estimates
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

def fee (C : ℝ) := 10^11*C^2

namespace Room
variable (s : Room b Z P C N w t)
include s

theorem keep : C ≤ fee C := by
  unfold fee
  linarith only [le_self_pow₀ s.oneC (by decide : (2:ℕ) ≠ 0),s.posC]

theorem witness (hb : 4 ∣ B) (hmesh : 2*Atlas.step B*(Z*N^5) ≤ w) :
    ∃ (f : Site B → ℝ) (T : Kernel B), (∀ p, f (-p) = f p) ∧ (∑ p, f p = t^2) ∧
      Full (Duet.tip B) T ∧
      level f T + Moss.mass4 T t N/6 ≤ N^8*size t w ∧
      first (Duet.residual t f T) + Moss.loss4 T t N ≤ fee C*price t w/N ∧
      expense (Duet.tip B) f T + Moss.motion4 (Duet.tip B) T t N/6 ≤ price t w*allowance (fee C) N ∧
      expense (Duet.tip B) (push f) (lift (Duet.tip B) T) +
        24*Moss.motion4 (Duet.tip B) T t N/6 ≤ fee C*price t w/N := by
  obtain ⟨f,T,hf,hs,hu,h₁,h₂,h₃,h₄,h₅,h₆⟩ := s.coefficients hb s.nat s.positive s.amp.le
    s.tune hmesh (s.spare (by decide)) s.edge
  have h₇ := s.four_loss h₂ h₃
  have h₈ := s.four_motion h₂ h₅
  have hp := s.price_pos
  have hn := s.npos
  have hc := s.posC
  have hm : C*price t w/N ≤ C^2*price t w/N := by
    gcongr
    exact le_self_pow₀ s.oneC (by decide)
  have hv : 0 ≤ C^2*price t w/N := by positivity
  refine ⟨f,T,hf,hs,hu,s.level_bound h₁ h₂,?_,?_,?_⟩
  · unfold fee
    linear_combination h₄ + h₇ + 497*hm + (10^11-497)*hv
  · unfold allowance at h₅ ⊢
    unfold fee
    linear_combination h₅ + h₈/6 + hm + (10^11-1-(10:ℝ)^9/6)*hv
  · unfold fee
    linear_combination h₆ + 4*h₈ + hm + (10^11-1-4*10^9)*hv

theorem trial (hb : 4 ∣ B) (hr : 0 < R) (hB : 2*R ≤ B)
    (hmesh : 2*Atlas.step B*(Z*N^5) ≤ w)
    (ha : N^8*size t w ≤ a^2) (ha' : 0 ≤ a)
    (hd : fee C*price t w/N ≤ d^2) (hd' : 0 ≤ d)
    (hg : price t w*allowance (fee C) N ≤ g^2) (hg' : 0 ≤ g)
    (hn : 0 < n) (hn' : n < 1) (hs : 4*(overhead B a * a) ≤ t)
    (hm : n + loss R B t a d ≤ (t-4*(overhead B a * a))^2) :
    reduced .hard n ≤ Duet.cost R B a g +
      Mosaic.Ramp.bend R (overhead B a*a) (overhead B a*d) + 10*loss R B t a d := by
  obtain ⟨f,T,hf,hsum,hu,h₁,h₂,h₃,h₄⟩ := s.witness hb hmesh
  have he := (Moss.trial hr hB s.nat (axis hb) hf hu hsum s.amp.le
    (h₁.trans ha) ha' (h₂.trans hd) hd' (h₃.trans hg) hg' (h₄.trans hd) hd'
    hn hn' hs).1 1 zero_lt_one hm
  norm_num at he
  exact he

end Room

end LogTrial
end Moat
