module

public import Moat.SpokeMeet

/-! # Matching a fixed reference energy scale to the radial decomposition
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

theorem choose (hh : 0 < h) (ha : h ≤ a) (hj : a ≤ 4^j*h) :
    ∃ i ≤ j, ∃ b : ℝ, h ≤ b ∧ b ≤ 4*h ∧ a = 4^i*b := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul] at hj
    exact ⟨0,le_rfl,a,ha,by linarith,by simp⟩
  | succ j ih =>
    by_cases he : a ≤ 4^j*h
    · obtain ⟨i,hi,hb⟩ := ih he
      exact ⟨i,Nat.le_succ_of_le hi,hb⟩
    rw [pow_succ',mul_assoc] at hj
    exact ⟨j,Nat.le_succ _,a/4^j,
      (le_div_iff₀' (by positivity)).mpr (le_of_not_ge he),
      (div_le_iff₀' (by positivity)).mpr (by linarith only [hj]),
      (mul_div_cancel₀ _ (by positivity)).symm⟩

def rate (L N : ℕ) (r d τ : ℝ) :=
  √(volume L/τ)+Spoke.angular d τ/(r*τ)*√N

def budget (ψ : Wave (Site L)) (N j : ℕ) (h r d τ : ℝ) :=
  h*√N*((√j+1)*rate L N r d τ + √(fund ψ h (Prism.zone L τ))/(r*τ))

theorem rate_pos (L N : ℕ) (d : ℝ) (hr : 0 < r) (ht : 0 < τ) :
    0 ≤ rate L N r d τ := by unfold rate Spoke.angular;positivity

theorem budget_pos (ψ : Wave (Site L)) (N j : ℕ) (d : ℝ) (hh : 0 < h)
    (hr : 0 < r) (ht : 0 < τ) :
    0 ≤ budget ψ N j h r d τ := by unfold budget rate Spoke.angular;positivity

variable {rep : Repulsion}

theorem total (hψ : State rep N ψ) (hh : 0 < h) (he : kinetic ψ ≤ h^2*N)
    (hb : h ≤ b) : √(fund ψ b univ) ≤ 4*√N := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (fund_pos ..),mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  exact ((fund_height ψ hh hb univ).trans (fund_upper hψ hh he _)).trans_eq (by ring)

theorem energy (hh : 0 < h) (he : kinetic ψ ≤ h^2*N) : √(kinetic ψ) ≤ h*√N := by
  simpa only [sqrt_mul (sq_nonneg _),sqrt_sq hh.le] using sqrt_le_sqrt he

theorem rate_bound (hψ : State rep N ψ) (hh : 0 < h) (he : kinetic ψ ≤ h^2*N)
    (hb : h ≤ b) (hr : 0 < r) (ht : 0 < τ) (d : ℝ) :
    base ψ b r d τ ≤ 10^155*rate L N r d τ := by
  have ha : 0 ≤ Spoke.angular d τ := by unfold Spoke.angular;positivity
  have hv := mul_le_mul_of_nonneg_left (total hψ hh he hb)
    (by positivity : 0 ≤ Spoke.angular d τ/(r*τ))
  rw [base,rate]
  linarith only [hv,sqrt_nonneg (volume L/τ),
    show 0 ≤ Spoke.angular d τ/(r*τ)*√N by positivity]

theorem toll_bound (hψ : State rep N ψ) (hh : 0 < h) (he : kinetic ψ ≤ h^2*N)
    (hb : h ≤ b) (hb' : b ≤ 4*h) (hr : 0 < r) (ht : 0 < τ) :
    toll ψ b r τ ≤
      10^157*(h*√N)*(√(fund ψ h (Prism.zone L τ))/(r*τ)) := by
  rw [toll,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hx : √(fund ψ b (Prism.zone L τ)) ≤ √(fund ψ h (Prism.zone L τ)) :=
    sqrt_le_sqrt (fund_height ψ hh hb (Prism.zone L τ))
  have hy := total hψ hh he hb
  have h₀ := hh.trans_le hb
  have hm := mul_le_mul hb' (mul_le_mul hx hy (sqrt_nonneg _) (sqrt_nonneg _))
    (by positivity) (by positivity)
  linarith only [hm,show 0 ≤ h*√N*√(fund ψ h (Prism.zone L τ)) by positivity]

theorem scale_bound (hψ : State rep N ψ) (hh : 0 < h) (he : kinetic ψ ≤ h^2*N)
    (hb : h ≤ b) (hb' : b ≤ 4*h) (hn : n ≤ j) :
    b*√(fund ψ b univ) + (√n+√j)*√(kinetic ψ) ≤
      16*(h*√N)*(√j+1) := by
  have hv := mul_le_mul hb' (total hψ hh he hb) (sqrt_nonneg _) (by positivity)
  have hm := sqrt_le_sqrt ((Nat.cast_le (α:=ℝ)).mpr hn)
  have hx := mul_le_mul (add_le_add hm (le_refl (√(j:ℝ)))) (energy hh he)
    (sqrt_nonneg _) (by positivity)
  linarith only [hv,hx,show 0 ≤ h*√N*√j by positivity]

theorem fixed (hψ : State .hard N ψ) (hm : Free M) (p : Slice L h (r*τ) r d τ)
    (hw : Window r d τ Z f m) (he : kinetic ψ ≤ h^2*N) (hj : 3 ≤ 4^j*h) :
    |line M ψ (cut (shell L (r*τ)) f)
      (fun i => cut (shell L (r*τ)) (Screen.front Z m i))| ≤
      10^159*budget ψ N j h r d τ := by
  have hh := p.pos
  have hr := p.rpos
  have ht := p.tau
  have h₀ : r*τ ≤ 4^j*h := by linarith only [p.layer.le,p.layer.small,hj]
  obtain ⟨i,hi,b,hb,hb',hbi⟩ := choose hh p.inner h₀
  have pb : Slice L b (r*τ) r d τ := ⟨hh.trans_le hb,
    p.mesh.trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)),
    hbi.symm ▸ le_mul_of_one_le_left (hh.trans_le hb).le (one_le_pow₀ (by norm_num)),
    le_rfl,p.factor,p.ratio,p.top,ht⟩
  have hu : 3 ≤ 4^j*(r*τ) :=
    hj.trans (mul_le_mul_of_nonneg_left p.inner (by positivity))
  refine (transverse hψ hm pb hw hbi hu).trans ?_
  have hv := rate_pos L N d hr ht
  have hb₀ := hh.trans_le hb
  have hx := mul_le_mul (rate_bound hψ hh he hb hr ht d) (scale_bound hψ hh he hb hb' hi)
    (by positivity) (by positivity)
  rw [budget]
  linarith only [hx,toll_bound hψ hh he hb hb' hr ht,
    show 0 ≤ h*√N*(√j+1)*rate L N r d τ by positivity,
    show 0 ≤ h*√N*(√(fund ψ h (Prism.zone L τ))/(r*τ)) by positivity]

end Spoke
end Moat
