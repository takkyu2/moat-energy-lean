module

public import Moat.ShellKnobs

/-! # Both tubes and the scattering range on a single mesh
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

omit [NeZero B] in
theorem mesh_frame (c : Constants b Z L) (hb : 4 ∣ B)
    (hx : 1 ≤ x) (hc : 1 ≤ C) (hs : 40*x ≤ C*margin (patch b x)) (hw : 0 < w)
    (hm : 2*Atlas.step B*C ≤ w) (ht : C^3*w ≤ 1) :
    Frame B (patch b x) (4*x) (ratio x) (tolerance x) C w := by
  have hp := zero_lt_one.trans_le hx
  have hc' := zero_lt_one.trans_le hc
  obtain ⟨ha,ha',_,he,_⟩ := tol hx
  have hg := gap hx hc hs
  refine ⟨dvd_trans (by decide : 2 ∣ 4) hb,(c.beta hx).1,(c.beta hx).2,by linarith,
    ratio_pos hx,ratio_lt hx,ha,by linarith,?_,by linarith,hw,?_,?_⟩
  · linarith only [he,mul_pos (ratio_pos hx) ha]
  · refine le_trans ?_ hg
    rw [le_div_iff₀ hc']
    have hl := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (show 2 ≤ (3:ℕ) by decide)) hw.le
    linarith only [hl,ht]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hg hw.le)
    rw [div_mul_eq_mul_div,le_div_iff₀ hc']
    linarith only [hm,mul_le_mul_of_nonneg_right ht hw.le]

theorem mesh_range (c : Constants b Z L) (hb : 4 ∣ B)
    (hx : 1 ≤ x) (hc : 1 ≤ C) (hs : 40*x ≤ C*margin (patch b x)) (hw : 0 < w)
    (hm : 2*Atlas.step B*C ≤ w) (hl : 16*x*C*w ≤ h)
    (hd : 4*h ≤ D) (ht : 32*x*C^2*D ≤ 1) :
    Scatter.Range B (ratio x) (4*x) (margin (patch b x)) C (tolerance x) (C*w) h D := by
  have hp := zero_lt_one.trans_le hx
  have hc' := zero_lt_one.trans_le hc
  have hh : 0 < h := lt_of_lt_of_le (by positivity) hl
  have hD : 0 < D := by linarith
  obtain ⟨ha,ha',h₁,h₂,h₃⟩ := tol hx
  have h₄ : C*w ≤ tolerance x*h := by
    rw [tolerance,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)];linarith only [hl]
  have h₅ : 2*Atlas.step B ≤ tolerance x*h :=
    (le_mul_of_one_le_right (by have := Atlas.step_pos B;positivity) hc).trans
      (hm.trans ((le_mul_of_one_le_left hw.le hc).trans h₄))
  refine ⟨hb,ratio_pos hx,ratio_lt hx,by linarith,margin_pos (c.beta hx).1,
    (margin_le (c.beta hx).1 (c.beta hx).2).trans (by norm_num),hc,by linarith,ha,ha',
    h₁,h₂,by positivity,h₄,?_,h₅,hd,?_,?_⟩
  · linarith only [h₅,mul_le_mul_of_nonneg_right h₃ hh.le,Atlas.step_pos B]
  · apply le_of_mul_le_mul_left _ hc'
    have hu := le_mul_of_one_le_left (show 0 ≤ C^2*D by positivity) hx
    linarith only [hu,ht,hx,hs]
  · rw [tolerance,le_div_iff₀ (by positivity)]
    linarith only [ht]

theorem frames (c : Constants b Z L) (hb : 4 ∣ B)
    (hx : 1 ≤ x) (hc : 1 ≤ C) (hs : 40*x ≤ C*margin (patch b x)) (hw : 0 < w)
    (hm : 2*Atlas.step B*C ≤ w) (hl : 16*x*C*w ≤ h)
    (hd : 4*h ≤ D) (ht : 32*x*C^2*D ≤ 1) :
    Frame B (patch b x) (4*x) (ratio x) (tolerance x) C w ∧
    Frame B (patch b x) (4*x) (ratio x) (tolerance x) C (h/C) ∧
    Scatter.Range B (ratio x) (4*x) (margin (patch b x)) C (tolerance x) (C*w) h D := by
  have hp := zero_lt_one.trans_le hx
  have hc' := zero_lt_one.trans_le hc
  have hh : 0 < h := lt_of_lt_of_le (by positivity) hl
  have hD : 0 < D := by linarith
  have he : w ≤ h/C := by
    rw [le_div_iff₀ hc']
    linarith only [hl,le_mul_of_one_le_left (mul_pos hc' hw).le hx,mul_pos hc' hw]
  have hv : C^3*(h/C) ≤ 1 := by
    rw [show C^3*(h/C) = C^2*h by field_simp]
    linarith only [ht,le_mul_of_one_le_left (show 0 ≤ C^2*D by positivity) hx,
      mul_le_mul_of_nonneg_left hd (sq_nonneg C),mul_pos (sq_pos_of_pos hc') hh]
  exact ⟨mesh_frame c hb hx hc hs hw hm ((mul_le_mul_of_nonneg_left he (by positivity)).trans hv),
    mesh_frame c hb hx hc hs (by positivity) (hm.trans he) hv,mesh_range c hb hx hc hs hw hm hl hd ht⟩

end LogShell
end Moat
