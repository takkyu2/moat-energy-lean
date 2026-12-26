module

public import Moat.PrismFare
public import Moat.GlideMove

/-! # Translation increments summable down to the energy scale
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Prism
open Moat.SpanPair
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}

open Moat.Opposite
variable {k' l' : Site L} {τ w a b : ℝ}


open Moat.Pane
variable {Q : Site L}

open Moat.Dual Moat.Localized
variable {S R X : Finset (Site L)} {N j : ℕ} {ψ : Wave (Site L)}
  {M : Family L Unit (Site L)} {rep : Repulsion}
  {W : Site L → Site L → Site L → ℝ} {U : Site L → Site L → ℝ}
open Moat.Glide
variable {h : ℝ} {n m : ℕ} {D : Finset (Site L)}

theorem multiplier (p : Sector r τ Z f g) (hy : Blur τ a Y) (hat : a ≤ t)
    (ha : 10^4*a ≤ τ^2) (hh : 0 < h) (hha : h ≤ a) (hl : 1 ≤ h*L)
    (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) (hm : Free M) (hu : ‖ψ‖ = 1)
    (hw : Around U (liftAt Z f g r τ) τ t) (hA : 0 ≤ A) (he : ∀ P, ∑ i, U P i^2 ≤ A^2) :
    |rect (bundle ψ M (smear Y (Lens.raw U))) S R| ≤
      10^70*A*price ψ h R τ t a*√(occ ψ S) := by
  refine estimate (W:=fun P _ i => U P i) hy hat hh hha hl hr hm hu ?_ hA
    (fun _ P _ _ c _ => Track.fixed _ P c U (sq_nonneg _) (he P))
  intro P q hv
  obtain ⟨hq,k,hk,z,hz,rfl,i,hi⟩ := hv
  obtain ⟨Q,hy₁,hy₂,hy₃⟩ := hw _ _ hi
  have ht := hy.size.trans_le hat
  have hk' : Thin t k := mem_shell.mp (hs hk)
  have hq' : Thin t q := mem_shell.mp (hr hq)
  exact ⟨p.anchor hy₃ hy₁ hy₂ hk' hq' ((hy.shift _ hz _).trans (by linarith)),
    hy.near hz hat (by linarith [hy.size]) hk' hq'⟩

theorem outer (p : Sector r τ Z f g) (hy : Blur τ a Y) (hat : a ≤ t)
    (ha : 10^4*a ≤ τ^2) (hh : 0 < h) (hha : h ≤ a) (hl : 1 ≤ h*L)
    (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) (hm : Free M) (hu : ‖ψ‖ = 1) :
    |rect (bundle ψ M (smear Y (Lens.raw (liftAt Z f g r τ)))) S R| ≤
      10^70*2*price ψ h R τ t a*√(occ ψ S) :=
  multiplier p hy hat ha hh hha hl hs hr hm hu (fun P _ he => ⟨P,by rw [dist_zero];linarith [hy.size],
    by rw [dist_zero];positivity,he⟩) (by norm_num) (fun P => (p.norm P).trans_eq (by norm_num))

theorem changing (p : Sector r τ Z f g) (hy : Blur τ a Y) (hat : a ≤ t)
    (ha : 10^4*a ≤ τ^2) (hh : 0 < h) (hha : h ≤ a) (hl : 1 ≤ h*L) (hy' : Blur τ b X) (hbt : b ≤ t) (hb : 10^4*b ≤ τ^2)
    (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) (hm : Free M) (hu : ‖ψ‖ = 1) :
    |rect (bundle ψ M (smear Y (Lens.raw (liftAt Z f g r τ) -
      smear X (Lens.raw (liftAt Z f g r τ))))) S R| ≤
      10^70*(10^34*(b/(r*τ)))*price ψ h R τ t a*√(occ ψ S) := by
  have hyτ := hy.theta
  have hy₀ := p.window.1
  have hb' := hy'.size
  rw [raw_diff hy'.pos]
  refine multiplier p hy hat ha hh hha hl hs hr hm hu (diff_around hy' hbt hb _) (by positivity) ?_
  intro P
  refine diff_bound hy'.pos ?_
  intro z hz
  refine (p.increment P (P+z)).trans ?_
  rw [mul_pow,show ((10:ℝ)^34)^2=10^68 from (pow_mul _ 34 2).symm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (dist_nonneg hyτ.le ..)
    (by positivity)) (div_le_div_of_nonneg_right (by rw [dist_comm];exact hy'.shift z hz P)
      (by positivity)) 2) (by positivity)


theorem comparable (hτ : 0 < τ) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hba : b ≤ 4*a) :
    price ψ h R τ t a ≤ 2*price ψ h R τ t b := by
  have he : √b ≤ 2*√a := by
    rw [show (4:ℝ) = 2^2 by norm_num] at hba
    simpa only [sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ) ≤ 2)] using
      sqrt_le_sqrt hba
  have hv : Prism.span τ t/√a ≤ 2*(Prism.span τ t/√b) := by
    have hs := span_pos hτ ht
    field_simp
    exact he.trans_eq (mul_comm ..)
  rw [price,price]
  linarith only [mul_le_mul_of_nonneg_right hv (sqrt_nonneg (fund ψ h R)),
    show 0 ≤ t*√(volume L/τ) by positivity]

def moving (ψ : Wave (Site L)) (h : ℝ) (R : Finset (Site L)) (r τ t a : ℝ) :=
  10^105*(a/(r*τ))*price ψ h R τ t a

theorem moving_pos (hr : 0 < r) (hτ : 0 < τ) (ht : 0 < t) (ha : 0 < a) :
    0 ≤ moving ψ h R r τ t a :=
  mul_nonneg (by positivity) (price_pos hτ ht ha)

theorem half (hr : 0 < r) (hτ : 0 < τ) (ht : 0 < t) (ha : 0 < a) :
    moving ψ h R r τ t (a/4) ≤ moving ψ h R r τ t a/2 := by
  have he := comparable (ψ:=ψ) (R:=R) (h:=h) hτ ht (by positivity : 0 < a/4) ha (by linarith)
  unfold moving
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

theorem changing_le (hr : 0 < r) (hτ : 0 < τ) (ht : 0 < t)
    (ha : 0 < a) (hc : 0 < d) (hda : d ≤ 4*a) (hbd : b ≤ d) :
    10^70*(10^34*(b/(r*τ)))*price ψ h R τ t a ≤ moving ψ h R r τ t d := by
  have hh : 0 ≤ price ψ h R τ t a := price_pos hτ ht ha
  have hh' : 0 ≤ price ψ h R τ t d := price_pos hτ ht hc
  rw [moving]
  refine le_trans (b:=10^70*(10^34*(d/(r*τ)))*(2*price ψ h R τ t d)) ?_ ?_
  · exact mul_le_mul
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hbd (by positivity)) (by norm_num)) (by norm_num))
      (comparable hτ ht ha hc hda) hh (by positivity)
  linarith only [show 0 ≤ d/(r*τ)*price ψ h R τ t d by positivity]

theorem shift (p : Sector r τ Z f g) (hu : ‖ψ‖ = 1) (hm : Free M)
    (hh : 0 < h) (hl : 1 ≤ h*L) (hha : h ≤ a)
    (hab : a ≤ b) (hba : b ≤ 4*a) (hbt : b ≤ t) (hτ : 10^4*b ≤ τ^2)
    (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) :
    |rect (bundle ψ M (target Z f g r τ b - target Z f g r τ a)) S R| ≤
      2*moving ψ h R r τ t b*√(occ ψ S) := by
  have ha := hh.trans_le hha
  have hb := ha.trans_le hab
  have ht := hb.trans_le hbt
  have hx := tiles_blur (L:=L) p.pos p.top ha (by linarith)
  have hy := tiles_blur (L:=L) p.pos p.top hb (by linarith)
  rw [Glide.target,Glide.target,smear_difference,rect_bundle_sub,two_mul,add_mul]
  exact (abs_sub ..).trans (add_le_add
    ((changing p hy hbt hτ hh (hha.trans hab) hl hx (hab.trans hbt)
      (by linarith) hs hr hm hu).trans (mul_le_mul_of_nonneg_right
      (changing_le p.window.1 p.pos ht hb hb (by linarith) hab) (sqrt_nonneg _)))
    ((changing p hx (hab.trans hbt) (by linarith) hh hha hl hy hbt hτ hs hr hm hu).trans
      (mul_le_mul_of_nonneg_right (changing_le p.window.1 p.pos ht ha hb hba le_rfl)
        (sqrt_nonneg _))))

theorem moves (p : Sector r τ Z f g) (hu : ‖ψ‖ = 1) (hm : Free M)
    (hh : 0 < h) (hl : 1 ≤ h*L) (hha : h ≤ a) (hat : a ≤ t) (hτ : 10^4*a ≤ τ^2)
    (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) :
    |rect (bundle ψ M (target Z f g r τ a - target Z f g r τ h)) S R| ≤
      4*moving ψ h R r τ t a*√(occ ψ S) := by
  have ha := hh.trans_le hha
  have ht := ha.trans_le hat
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (a/h) (by norm_num : (1:ℝ) < 4)
  rw [div_lt_iff₀ hh] at hj
  induction j generalizing a with
  | zero =>
    rw [pow_zero,one_mul] at hj
    exact False.elim (not_lt_of_ge hha hj)
  | succ j ih =>
    have hc := moving_pos (ψ:=ψ) (h:=h) (R:=R) p.window.1 p.pos ht ha
    by_cases he : a ≤ 4*h
    · exact (shift p hu hm hh hl le_rfl hha he hat hτ hs hr).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hc]) (sqrt_nonneg _))
    rw [pow_succ',mul_assoc] at hj
    have hx := shift p hu hm hh hl (by linarith : h ≤ a/4) (by linarith)
      (by linarith) hat hτ hs hr
    have hy := ih (by linarith : h ≤ a/4) (by linarith) (by linarith) (by positivity)
      (by linarith)
    rw [rect_bundle_sub] at hx hy ⊢
    refine (abs_sub_le _ (rect (bundle ψ M (target Z f g r τ (a/4))) S R) _).trans
      ((add_le_add hx hy).trans ?_)
    rw [←add_mul]
    have h₀ := half (ψ:=ψ) (h:=h) (R:=R) p.window.1 p.pos ht ha
    exact mul_le_mul_of_nonneg_right (by linarith only [h₀]) (sqrt_nonneg _)

theorem high (p : Sector r τ Z f g) (hu : ‖ψ‖ = 1) (hm : Free M)
    (hh : 0 < h) (hl : 1 ≤ h*L) (hha : h ≤ a) (hat : a ≤ t) (hτ : 10^4*a ≤ τ^2)
    (ha : a ≤ r*τ) (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) :
    |rect (bundle ψ M (Glide.target Z f g r τ h)) S R| ≤
      10^106*price ψ h R τ t a*√(occ ψ S) := by
  have he := moves p hu hm hh hl hha hat hτ hs hr
  have hx := outer p (tiles_blur (L:=L) p.pos p.top (hh.trans_le hha) (by linarith))
    hat hτ hh hha hl hs hr hm hu
  rw [rect_bundle_sub,abs_sub_comm] at he
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans he)).trans ?_
  refine (add_le_add le_rfl hx).trans ?_
  rw [←add_mul,moving]
  have hv := price_pos (ψ:=ψ) (h:=h) (R:=R) p.pos (hh.trans_le (hha.trans hat)) (hh.trans_le hha)
  have ht := mul_le_mul_of_nonneg_right ((div_le_one (mul_pos p.window.1 p.pos)).mpr ha) hv
  exact mul_le_mul_of_nonneg_right (by linarith only [ht,hv]) (sqrt_nonneg _)

end Prism
end Moat
