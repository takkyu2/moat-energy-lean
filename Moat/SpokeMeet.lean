module

public import Moat.SpokeSum

/-! # Close the inner and outer shell bounds using the hard-core identity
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


variable {N : ℕ}

theorem bulk_le (p : Slice L h (r*τ) r d τ) (ψ : Wave (Site L)) :
    Prism.bulk ψ h τ (r*τ) ≤ base ψ h r d τ := by
  have hr := p.rpos
  have ht := p.tau
  have hd := p.dpos
  have he : 1/(τ*√(r*τ)) ≤ angular d τ/(r*τ) := by
    have hx : r ≤ d := by linarith only [p.factor,hr]
    have hh := (sqrt_le_sqrt (div_le_div_of_nonneg_right hx ht.le :
        r/τ ≤ d/τ)).trans (le_add_of_nonneg_left (sqrt_nonneg τ))
    rw [show r/τ=r*τ/τ^2 by field_simp,sqrt_div (by positivity),sqrt_sq ht.le] at hh
    rw [show 1/(τ*√(r*τ)) = √(r*τ)/τ/(r*τ) by
      field_simp;rw [sq_sqrt (by positivity)]]
    exact div_le_div_of_nonneg_right hh (by positivity)
  rw [Prism.bulk,base,div_eq_inv_mul (√(fund ψ h univ)) (τ*√(r*τ)),←one_div]
  refine mul_le_mul (by norm_num) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right he (sqrt_nonneg _))) ?_ (by norm_num)
  positivity

theorem local_le (p : Slice L h (r*τ) r d τ) (ψ : Wave (Site L)) :
    2*Prism.localFee ψ h τ (r*τ) / √(r*τ) ≤ toll ψ h r τ := by
  have hh := p.pos
  have hr := p.rpos
  have ht := p.tau
  rw [Prism.localFee,toll,←mul_div_assoc,div_div,Real.mul_self_sqrt (by positivity)]
  exact div_le_div_of_nonneg_right (by
    linarith only [show 0 ≤ h*(√(fund ψ h (Prism.zone L τ))*√(fund ψ h univ)) by positivity])
      (by positivity)

theorem correction_le (p : Slice L h (r*τ) r d τ) (ψ : Wave (Site L)) :
    10^12*h*Ribbon.charge ψ h r τ (r*τ)/(r*τ) ≤
      base ψ h r d τ*h*√(fund ψ h univ) + toll ψ h r τ := by
  have hh := p.pos
  have hr := p.rpos
  have ht := p.tau
  have hv := volume_pos L
  have he : √(r*(r*τ)*volume L) = r*τ*√(volume L/τ) := by
    conv_rhs => rw [←sqrt_sq (mul_pos hr ht).le,←sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
  rw [Ribbon.charge,he,add_mul,mul_add,add_div]
  refine add_le_add ?_ ?_
  · have ha : 0 ≤ angular d τ := by unfold angular;positivity
    rw [show 10^12*h*(r*τ*√(volume L/τ)*√(fund ψ h univ))/(r*τ) =
        (10^12*√(volume L/τ))*h*√(fund ψ h univ) by field_simp]
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hh.le
    rw [base]
    linarith only [sqrt_nonneg (volume L/τ),
      show 0 ≤ angular d τ/(r*τ)*√(fund ψ h univ) by positivity]
  rw [toll]
  gcongr <;> norm_num

theorem high (hψ : State .hard N ψ) (hm : Free M) (p : Slice L h (r*τ) r d τ)
    (hw : Window r d τ Z f m) (hn : 3 ≤ 4^n*(r*τ)) :
    |level (bundle ψ M (Glide.target Z f m r τ h)) (r*τ)| ≤
      8*base ψ h r d τ*(√n*√(kinetic ψ)) + toll ψ h r τ := by
  refine (Prism.shell_target hψ hm hw.toSector p.pos p.mesh p.inner le_rfl
    (by linarith only [p.tiny,p.tpos]) hn).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bulk_le p ψ)
    (by norm_num)) (by positivity)) (local_le p ψ)

theorem transverse (hψ : State .hard N ψ) (hm : Free M) (p : Slice L h (r*τ) r d τ)
    (hw : Window r d τ Z f m) (hj : r*τ = 4^j*h) (hn : 3 ≤ 4^n*(r*τ)) :
    |line M ψ (cut (shell L (r*τ)) f)
      (fun i => cut (shell L (r*τ)) (Screen.front Z m i))| ≤
      10*base ψ h r d τ*(h*√(fund ψ h univ) + (√j+√n)*√(kinetic ψ)) +
      5*toll ψ h r τ := by
  have hh := p.pos
  have he := (Ribbon.correction hψ.unit hm p.layer hh hw p.ratio).trans (correction_le p ψ)
  have hx := low hψ.unit hm p hw hj
  have hy := high hψ hm p hw hn
  rw [test,level,rect_bundle_sub,←level,←level] at hx
  rw [Relay.level_eq,abs_sub_comm] at he
  have h₁ := (abs_sub_abs_le_abs_sub ..).trans he
  have h₂ := (abs_sub_abs_le_abs_sub ..).trans hx
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₁
  have hb := base_pos ψ h d p.rpos p.tau
  linarith only [h₁,h₂,hy,show 0 ≤ base ψ h r d τ*h*√(fund ψ h univ) by positivity,
    show 0 ≤ base ψ h r d τ*√j*√(kinetic ψ) by positivity,
    show 0 ≤ base ψ h r d τ*√n*√(kinetic ψ) by positivity]

end Spoke
end Moat
