module

public import Moat.RelayDrift

/-! # Transverse packet bound up to a logarithmic loss in the normal term
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Relay
open Moat.Dual Moat.Spectral Moat.Localized Moat.Aperture Moat.Chords Moat.Across

variable {L : ℕ} [NeZero L] {I J A X : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype X]
    {D C r d t a b : ℝ} {v : Site L → I → Ink L}
    {M : Family L Unit I} {ψ : Wave (Site L)} {N : ℕ} {rep : Repulsion}
    {p f : I → Site L → ℝ} {g : Site L → ℝ}

open Moat.Pane Moat.Cloud Moat.SpanPair
variable {S R Z Y : Finset (Site L)} {k q z i : Site L} {τ : ℝ}

variable {m : Site L → ℝ} {T : Family L Unit (Site L)} {w h : ℝ} {j : ℕ}


theorem low (p : Sector r τ Z m g) (hψ : State rep N ψ) (hm : Free T)
    (hh : 0 < h) (hl : 1 ≤ t*L) (hht : h ≤ t) (ht : t ≤ r*τ)
    (ht' : 10^4*t ≤ τ^2) (hr : r ≤ 1/1000) (hj : t ≤ 4^j*h) :
    Side.Charged (bundle ψ T (Glide.source Z m g-Glide.target Z m g r τ h))
      ψ (shell L t) (10^124*Glide.speed L N j r τ*t) := by
  have hu := hh.trans_le hht
  refine ((drift p hψ hm hu ht hr hl j).gap (Glide.low p hψ hm hh hl hht ht ht' hj)).increase ?_
  linarith only [mul_nonneg hu.le (Glide.speed_pos L N j p.window.1 p.pos)]

def fullWidth (ψ : Wave (Site L)) (N j : ℕ) (r τ h : ℝ) :=
  10^126*Glide.speed L N j r τ*(h*√N+√j*√(kinetic ψ))

theorem low_sum (p : Sector r τ Z m g) (hψ : State rep N ψ) (hm : Free T)
    (hh : 0 < h) (hl : 1 ≤ h*L) (ht : a ≤ r*τ)
    (ht' : 10^4*a ≤ τ^2) (hr : r ≤ 1/1000) (hj : a = 4^j*h) :
    |level (bundle ψ T (Glide.source Z m g-Glide.target Z m g r τ h)) a| ≤
      10^124*Glide.speed L N j r τ*h*√N +
        8*(10^124*Glide.speed L N j r τ)*(√j*√(kinetic ψ)) := by
  have hx := Glide.speed_pos L N j p.window.1 p.pos
  rw [hj]
  refine Glide.below hψ hh (by positivity) (Glide.symmetric_error ψ T Z m g r τ h) ?_
  intro i hi
  have ht₀ : h ≤ 4^i*h := le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))
  have hi' : 4^i*h ≤ 4^j*h := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hi) hh.le
  exact low p hψ hm hh (hl.trans (mul_le_mul_of_nonneg_right ht₀ (Nat.cast_nonneg L)))
    ht₀ (by linarith only [ht,hj,hi']) (by linarith only [ht',hj,hi']) hr hi'

theorem transverse (p : Sector r τ Z m g) (hψ : State .hard N ψ) (hm : Free T)
    (hh : 0 < h) (hl : 1 ≤ h*L) (ht : a ≤ r*τ) (ha : r*τ ≤ 4*a)
    (ht' : 10^4*a ≤ τ^2) (hr : r ≤ 1/1000) (hj : a = 4^j*h)
    (hs : 3 ≤ 4^j*a) :
    |line T ψ (cut (shell L a) m) (fun i => cut (shell L a) (Screen.front Z g i))| ≤
      fullWidth ψ N j r τ h := by
  have hha : h ≤ a := by rw [hj];exact le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))
  have hl' := hl.trans (mul_le_mul_of_nonneg_right hha (Nat.cast_nonneg L))
  have hx := Glide.shell_target hψ hm p hh hl' hha ht ha ht' hj.le hs
  have hy := low_sum p hψ hm hh hl ht ht' hr hj
  rw [level,rect_bundle_sub,←level,←level,level_eq] at hy
  have he := (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans hy)).trans
    (add_le_add le_rfl hx)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  have hsp := Glide.speed_pos L N j p.window.1 p.pos
  unfold fullWidth
  linarith only [he,show 0 ≤ Glide.speed L N j r τ*h*√N by positivity,
    show 0 ≤ Glide.speed L N j r τ*√j*√(kinetic ψ) by positivity]

end Relay
end Moat
