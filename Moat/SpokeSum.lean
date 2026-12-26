module

public import Moat.SpokeRadial

/-! # Uniform summation of the inner shells by a telescoping difference
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spoke
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Glide

variable {L : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b A B C : ℝ}
    {f g m : Site L → ℝ} {F J : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)}

open Moat.Jet

open Moat.Ribbon
variable {j n : ℕ} {K : Square L}


theorem sum_root (hh : 0 < h) (j : ℕ) :
    ∑ i ∈ range j, √(4^(i+1)*h) = 2*(√(4^j*h)-√h) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,ih,pow_succ',mul_assoc,Side.sqrt_next (by positivity : 0 < 4^j*h)]
    ring

theorem sum_radial (hh : 0 < h) (hj : r*τ = 4^j*h) :
    ∑ i ∈ range j, radial h (4^(i+1)*h) r τ ≤ 3 := by
  have ht : 0 < r*τ := hj.symm ▸ (by positivity : 0 < 4^j*h)
  simp only [radial,sum_add_distrib,←sum_div,sum_root hh,Prism.sum_inv hh,←hj]
  have he : 2*(√(r*τ)-√h)/√(r*τ) ≤ 2 :=
    (div_le_iff₀ (sqrt_pos.mpr ht)).mpr (by linarith only [sqrt_nonneg h])
  rw [div_self (sqrt_pos.mpr hh).ne']
  linarith only [he,show 0 ≤ √h/√(r*τ) by positivity]

omit [NeZero L] in
theorem Slice.sub (p : Slice L h t r d τ) (ha : h ≤ a) (ha' : a ≤ t) : Slice L h a r d τ :=
  ⟨p.pos,p.mesh,ha,ha'.trans p.outer,p.factor,p.ratio,p.top,p.tau⟩

theorem bottom (hψ : ‖ψ‖ = 1) (hm : Free M) (p : Slice L h t r d τ)
    (hw : Window r d τ Z f m) :
    |level (test ψ M Z f m r τ h) h| ≤
      2*base ψ h r d τ*h*√(fund ψ h univ) + 2*toll ψ h r τ := by
  have hh := p.pos
  have hr := p.rpos
  have hτ := p.tau
  have he := bound hψ hm (p.sub le_rfl p.inner) hw (shell L h) (shell L h)
    (subset_refl _) (subset_refl _) (Or.inl le_rfl)
  have hb := base_pos ψ h d hr hτ
  refine he.trans (add_le_add (mul_le_mul_of_nonneg_left
    ((budget ..).trans (budget_mono ψ h (subset_univ _))) (by positivity)) ?_)
  rw [mul_comm (2:ℝ) (toll ..)]
  refine mul_le_mul_of_nonneg_left ?_ (toll_pos ψ hh hr hτ)
  rw [radial,div_self (sqrt_pos.mpr hh).ne']
  have hv := (div_le_one (sqrt_pos.mpr (mul_pos hr hτ))).mpr
    (sqrt_le_sqrt (p.inner.trans p.outer))
  linarith only [hv]

theorem low (hψ : ‖ψ‖ = 1) (hm : Free M) (p : Slice L h (r*τ) r d τ)
    (hw : Window r d τ Z f m) (hj : r*τ = 4^j*h) :
    |level (test ψ M Z f m r τ h) (r*τ)| ≤
      2*base ψ h r d τ*h*√(fund ψ h univ) +
      16*base ψ h r d τ*(√j*√(kinetic ψ)) + 8*toll ψ h r τ := by
  have hh := p.pos
  have hr := p.rpos
  have hτ := p.tau
  have hb := base_pos ψ h d hr hτ
  have ht := toll_pos ψ hh hr hτ
  have hs := Prism.series (j:=j) (ψ:=ψ) (h:=h)
    (F:=fun t => toll ψ h r τ*radial h t r τ) hh
    (show 0 ≤ 2*base ψ h r d τ by positivity) (sym ψ M Z f m r τ h)
    (fun i hi => bound hψ hm (p.sub (le_mul_of_one_le_left hh.le
      (one_le_pow₀ (by norm_num))) ((mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hi) hh.le).trans_eq hj.symm)) hw)
  rw [←hj,←mul_sum] at hs
  have he := mul_le_mul_of_nonneg_left (sum_radial hh hj) ht
  have hv := (abs_sub_abs_le_abs_sub ..).trans hs
  linarith only [bottom hψ hm p hw,hv,he]

end Spoke
end Moat
