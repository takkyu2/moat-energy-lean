module

public import Moat.RelayBands

/-! # Different widths on the near and remote radial legs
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


theorem step_mask (L : ℕ) [NeZero L] (m : Site L → ℝ) (h : a ≤ w) :
    cut (shell L w) m-cut (shell L a) m = cut (shell L w \ shell L a) m := by
  funext k
  by_cases hk : k ∈ shell L a
  · simp [cut,hk,shell_mono L h hk]
  simp [cut,hk]

theorem line_diff (T : Family L Unit I) (ψ : Wave (Site L)) (f g : Site L → ℝ)
    (F : I → Site L → ℝ) :
    line T ψ (f-g) F = line T ψ f F - line T ψ g F := by
  rw [line,line,line,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => Record.P_sub ψ _ f g _

omit [NeZero L] in
theorem cut_front (Z : Finset (Site L)) (R : Finset (Site L)) (g : Site L → ℝ) :
    Screen.front Z (cut R g) = fun i => cut R (Screen.front Z g i) := by
  funext i k
  by_cases hk : k ∈ R <;> simp [cut,hk,Screen.front]

theorem widen (p : Sector r τ Z m g) (hψ : State rep N ψ) (hm : Free T)
    (ha : 0 < a) (hat : a = r*τ) (hr : r ≤ 1/1000) (hl : 1 ≤ a*L)
    (haw : a ≤ w) (j : ℕ) :
    |line T ψ (cut (shell L w) m) (Screen.front Z (cut (shell L a) g)) -
      line T ψ (cut (shell L a) m) (Screen.front Z (cut (shell L a) g))| ≤
      1000*Glide.speed L N j r τ*√(kinetic ψ) := by
  have h₀ := p.window.1
  have hx := hat.le.trans (mul_le_of_le_one_right h₀.le p.top)
  rw [←line_diff,step_mask _ m haw,cut_front]
  have he := first hψ.unit hm p.window p.outer.1 (subset_refl (shell L a))
    ha (by linarith) hx hl (by norm_num : (0:ℝ) ≤ 1)
    (fun k (_ : k ∈ shell L w \ shell L a) => p.inner.bound k)
  have ht := sqrt_le_sqrt (occ_tail ψ (S:=shell L w \ shell L a)
    ha (fun _ h => (mem_sdiff.mp h).2))
  rw [sqrt_div (kinetic_nonneg _),sqrt_sq ha.le] at ht
  have hv := compare p hψ ha hat.le (shell L a) j
  rw [←hat,div_self ha.ne',one_mul] at hv
  have hb : 0 ≤ rankFee L r a (occ ψ (shell L a)) := by unfold rankFee;positivity
  rw [mul_one] at he
  exact he.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 1000)) ht
    (sqrt_nonneg _) (mul_nonneg (by norm_num) (hb.trans hv))).trans_eq (by field_simp))

theorem wide (p : Sector r τ Z m g) (hψ : State .hard N ψ) (hm : Free T)
    (hh : 0 < h) (hl : 1 ≤ h*L) (hτ : 10^4*r ≤ τ) (hr : r ≤ 1/1000)
    (hj : r*τ = 4^j*h) (hs : 3 ≤ 4^j*(r*τ)) (hw : r*τ ≤ w) :
    |line T ψ (cut (shell L w) m) (Screen.front Z (cut (shell L (r*τ)) g))| ≤
      10^127*Glide.speed L N j r τ*(h*√N+(√j+1)*√(kinetic ψ)) := by
  have ha : 0 < r*τ := mul_pos p.window.1 p.pos
  have h₀ := Glide.speed_pos L N j p.window.1 p.pos
  have h₁ : h ≤ r*τ := by rw [hj];exact le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))
  have hm' := widen p hψ hm ha rfl hr
    (hl.trans (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _))) hw j
  have he := transverse p hψ hm hh hl le_rfl (by linarith : r*τ ≤ 4*(r*τ))
    (by linarith only [mul_le_mul_of_nonneg_right hτ p.pos.le]) hr hj hs
  rw [←cut_front] at he
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans hm')).trans ?_
  refine (add_le_add le_rfl he).trans ?_
  rw [fullWidth]
  linarith only [show 0 ≤ Glide.speed L N j r τ*h*√N by positivity,
    show 0 ≤ Glide.speed L N j r τ*√j*√(kinetic ψ) by positivity,
    show 0 ≤ Glide.speed L N j r τ*√(kinetic ψ) by positivity]

end Relay
end Moat
