module

public import Moat.Cutback

/-! # A common radial reduction followed by one cheaper one-sided reduction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cutback
open Moat.Chords Moat.Patchwork
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Spectral Moat.Dual Moat.Localized Moat.Cloud
variable {I : Type} [Fintype I] {P Q X Y E h D : ℝ} {z : Site L}
    {f : I → Site L → ℝ} {g : J → Site L → ℝ}
    {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)} {S R : Finset (Site L)}
variable {a b R₁ R₂ : ℝ} {M : Family L I J}

theorem drop (L N : ℕ) (ke : ℝ) (hh : 0 < h) (hr : r ≤ a) (ht : t ≤ 4*h) :
    toll L N ke r t h ≤ 2*Ladder.fee L a (√ke) (√N) h := by
  have hz := sqrt_le_sqrt ht
  rw [Side.sqrt_next hh] at hz
  have hu := sqrt_le_sqrt (mul_le_mul_of_nonneg_right hr (show 0 ≤ volume L by unfold volume; positivity))
  rw [toll,Ladder.fee,mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  have he : (√(a*volume L)*(2*√h)+2*√N)/h =
      2*(√(a*volume L)/√h+√N/h) := by
    have ht₀ := sqrt_pos.mpr hh
    field_simp
    linarith only [congrArg (√(a*volume L)*·) (sq_sqrt hh.le)]
  rw [←he]
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul hu hz (sqrt_nonneg _) (sqrt_nonneg _))
      (by linarith only [sqrt_nonneg (N:ℝ)])) hh.le

variable (hf : Packet d R₁ X P A f) (hg : Packet d R₂ Y Q A g)
    (hψ : State σ N ψ) (hm : Free M)
include hf hg hψ hm

theorem step (hh : 0 < h) (hL : 1 ≤ h*L) (ht : h ≤ t) (ht' : t ≤ 4*h)
    (hu : t ≤ 1/100) (ht₁ : t ≤ R₁) (ht₂ : t ≤ R₂) (hr : R₁ ≤ R₂) :
    |Spectral.level (Spectral.model ψ M f g) t-Spectral.level (Spectral.model ψ M f g) h| ≤
      40*A*Ladder.fee L R₂ (√(kinetic ψ)) (√N) h := by
  have hs := shell_mono L ht
  rw [Spectral.level,Spectral.level,rect_diff _ hs,transpose M ψ f g (shell L h)]
  have hc := hL.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
  have hb : ∀ k ∈ shell L t \ shell L h, k ∉ shell L h := fun _ he => (mem_sdiff.mp he).2
  have ha := mul_nonneg (by norm_num : (0:ℝ) ≤ 10) hf.nonneg
  refine (abs_add_le ..).trans ((add_le_add
    ((outside hf hg hψ hm hh (hh.trans_le ht) hu ht₂ hc hb (subset_refl _)).trans
      (mul_le_mul_of_nonneg_left (drop L N _ hh le_rfl ht') ha))
    ((outside hg hf hψ hm.flip hh (hh.trans_le ht) hu ht₁ hc hb hs).trans
      (mul_le_mul_of_nonneg_left (drop L N _ hh hr ht') ha))).trans_eq ?_)
  ring

theorem lower (hh : 0 < h) (hL : 1 ≤ h*L) (ht : h ≤ t)
    (hu : t ≤ 1/100) (ht₁ : t ≤ R₁) (hr : R₁ ≤ R₂) :
    |Spectral.level (Spectral.model ψ M f g) t-Spectral.level (Spectral.model ψ M f g) h| ≤
      80*A*Ladder.fee L R₂ (√(kinetic ψ)) (√N) h := by
  rw [show 80*A = 2*(40*A) by ring]
  have := hf.nonneg
  exact Ladder.series hh ht (L:=L) (U:=Spectral.level (Spectral.model ψ M f g))
    (sqrt_nonneg _) (sqrt_nonneg _) (by positivity) R₂
    (fun _ _ hh' h₁ h₂ h₃ => step hf hg hψ hm (hh.trans_le hh')
      (hL.trans (mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg _))) h₁ h₂ (h₃.trans hu)
      (h₃.trans ht₁) (h₃.trans (ht₁.trans hr)) hr)

theorem last (hh : 0 < h) (hL : 1 ≤ t*L) (ht : h ≤ t)
    (hu : t ≤ 1/100) (ht₁ : t ≤ R₁) :
    |Spectral.level (Spectral.model ψ M f g) t-
      rect (Spectral.model ψ M f g) (shell L t) (shell L h)| ≤
      10*A*toll L N (kinetic ψ) R₁ t h := by
  rw [Spectral.level,transpose M ψ f g,transpose M ψ f g,rect,rect]
  rw [←sum_sdiff (shell_mono L ht),add_sub_cancel_right]
  exact outside hg hf hψ hm.flip hh (hh.trans_le ht) hu ht₁ hL
    (fun _ h => (mem_sdiff.mp h).2) (subset_refl _)

end Cutback
end Moat
