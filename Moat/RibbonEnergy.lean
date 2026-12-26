module

public import Moat.RibbonSplit

/-! # Charge the radial factor once to the local kinetic energy
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ribbon
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Glide

variable {L : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b A B C : ℝ}
    {f g m : Site L → ℝ} {F J : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)}

open Moat.Jet


theorem pay_height (ψ : Wave (Site L)) (hh : 0 < h) (S : Finset (Site L)) :
    ∑ k ∈ S, height k^2*‖mode k ψ‖^2 ≤ (h*√(fund ψ h S))^2 := by
  rw [mul_pow,sq_sqrt (fund_pos ..),fund,Lens.amount,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [Track.tax];field_simp
  linarith only [sq_nonneg h,sq_nonneg (height k)]

theorem pay_scalar (ψ : Wave (Site L)) (hh : 0 < h) (hf : Arm r τ f) (S : Finset (Site L)) :
    Spectral.mass ψ (cut S (tick f)) ≤ (h*√(fund ψ h S))^2 := by
  refine le_trans ?_ (pay_height ψ hh S)
  rw [Spectral.mass,←sum_subset (subset_univ S) (by
    intro k _ hn
    simp [cut,hn])]
  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [cut,ite_eq_left hk]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf.tick_le k) 2

theorem pay_vector (ψ : Wave (Site L)) (hh : 0 < h) (hz : Frame r Z) (hg : Arm r τ g)
    (S : Finset (Site L)) :
    ∑ i, Spectral.mass ψ (cut S (paid (tip r Z g) i)) ≤
      10^8*(128*(h*√(fund ψ h S)))^2 := by
  rw [mul_pow (128:ℝ),←mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pay_height ψ hh S) (by positivity))
  rw [sum_mass,←sum_subset (subset_univ S) (by intro k _ hn;simp [cut,hn]),mul_sum]
  refine sum_le_sum fun k hk => ?_
  simp only [cut,ite_eq_left hk,paid,mul_pow,←sum_mul]
  have he : G k^2 = height k^2 := by rw [←abs_G,sq_abs]
  rw [he,←mul_assoc (10^8*128^2:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((plain hz hg S).sq hz hk) (sq_nonneg _)) (sq_nonneg _)

theorem tip_zone (hw : Window r d τ Z f m) (hk : k ∉ Prism.zone L τ) :
    quotient m τ k = 0 := by
  have hh : m k = 0 := by
    by_contra hn
    have ha := hw.other k hn
    exact hk (zone_of_gap hw.toSector.pos ha.1 ha.2
      (by rw [gap_zero];exact (half_pos hw.toSector.pos).le))
  simp [quotient,hh]

theorem line_zone (M : Family L Unit (Site L)) (ψ : Wave (Site L))
    (g : Site L → ℝ) (R : Finset (Site L))
    (hh : ∀ i k, k ∉ D → F i k = 0) :
    line M ψ g (fun i => cut R (F i)) =
    line M ψ g (fun i => cut (R ∩ D) (F i)) := by
  congr 1
  funext i k
  by_cases hk : k ∈ D
  · simp [cut,hk]
  simp [cut,hk,hh i k hk]

theorem level_join (M : Family L Unit (Site L)) (ψ : Wave (Site L)) (g : Site L → ℝ)
    (F : Site L → Site L → ℝ) (t : ℝ) :
    level (bundle ψ M (join g F)) t =
      2*line M ψ (cut (shell L t) g) (fun i => cut (shell L t) (F i)) := by
  rw [level,join,Relay.both_rect,two_mul]

def charge (ψ : Wave (Site L)) (h r τ t : ℝ) :=
  (√(r*t*volume L)+√(fund ψ h (Prism.zone L τ)))*√(fund ψ h univ)

theorem charge_pos (ψ : Wave (Site L)) (h r τ t : ℝ) : 0 ≤ charge ψ h r τ t := by
  unfold charge;positivity

theorem fee_right (ψ : Wave (Site L)) (h r τ t : ℝ) (R : Finset (Site L))
    (hs : S ⊆ Prism.zone L τ) :
    Relay.rankFee L r t (occ ψ R)*√(fund ψ h S) ≤ charge ψ h r τ t := by
  have he := budget_mono ψ h hs
  have hg := budget_mono ψ h (subset_univ S)
  have hx := (budget ψ h R).trans (budget_mono ψ h (subset_univ R))
  rw [Relay.rankFee,charge,add_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hg (sqrt_nonneg _))
    ((mul_le_mul hx he (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq (mul_comm ..))

theorem fee_left (ψ : Wave (Site L)) (h r τ t : ℝ) (S : Finset (Site L))
    (hr : R ⊆ Prism.zone L τ) :
    Relay.rankFee L r t (occ ψ R)*√(fund ψ h S) ≤ charge ψ h r τ t :=
  mul_le_mul (add_le_add le_rfl ((budget ψ h R).trans (budget_mono ψ h hr)))
    (budget_mono ψ h (subset_univ S)) (sqrt_nonneg _)
    (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))

theorem right_le (hu : ‖ψ‖ = 1) (hm : Free M) (hl : Layer L r t) (hh : 0 < h)
    (hw : Window r d τ Z f m) :
    |level (bundle ψ M (right Z f m r τ)) t| ≤ 10^11*h*charge ψ h r τ t := by
  let S := shell L t ∩ Prism.zone L τ
  let F := paid (tip r Z (quotient m τ))
  have hz : ∀ i k, k ∉ Prism.zone L τ → F i k = 0 :=
    fun i k hk => by simp only [F,paid,tip,tip_zone hw hk,zero_mul,zero_div]
  rw [right,level_join,line_zone M ψ _ _ hz,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he := second_le hu hm hl (fun q (_ : q ∈ shell L t) => hw.inner.bound q)
    (subset_refl _) (paid_short hw.window hl.mesh' (quotient m τ) S)
    zero_le_one (by positivity) (pay_vector ψ hh hw.window (quotients hw).1 S)
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hx := mul_le_mul_of_nonneg_left
    (fee_right ψ h r τ t (shell L t) (show S ⊆ Prism.zone L τ from inter_subset_right)) hh.le
  linarith only [hx,mul_nonneg hh.le (charge_pos ψ h r τ t)]

theorem left_le (hu : ‖ψ‖ = 1) (hm : Free M) (hl : Layer L r t) (hh : 0 < h)
    (hw : Window r d τ Z f m) (hd : d ≤ τ) :
    |level (bundle ψ M (left Z f m r τ)) t| ≤ 10^11*h*charge ψ h r τ t := by
  let R := shell L t ∩ Prism.zone L τ
  let F := tip r Z (signed (quotient m τ))
  have hz : ∀ i k, k ∉ Prism.zone L τ → F i k = 0 :=
    fun i k hk => by simp only [F,tip,signed,tip_zone hw hk,zero_mul,zero_div]
  rw [left,level_join,line_zone M ψ _ _ hz,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he := first_le hu hm hl hw.window (plain hw.window (quotients hw).2 R)
    (tip_short hw.window hl.mesh' _ R) inter_subset_left (by norm_num)
    (by positivity) (pay_scalar ψ hh (arms hw hd).2 (shell L t))
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hx := mul_le_mul_of_nonneg_left
    (fee_left ψ h r τ t (shell L t) (show R ⊆ Prism.zone L τ from inter_subset_right)) hh.le
  linarith only [hx,mul_nonneg hh.le (charge_pos ψ h r τ t)]

theorem correction (hu : ‖ψ‖ = 1) (hm : Free M) (hl : Layer L r t) (hh : 0 < h)
    (hw : Window r d τ Z f m) (hd : d ≤ τ) :
    |level (bundle ψ M (adj Z f m)) t - level (bundle ψ M (source Z f m)) t| ≤
      10^12*h*charge ψ h r τ t/(r*τ) := by
  rw [level,level,split_rect hl.rpos hw.toSector.pos,add_sub_cancel_left,abs_div,
    abs_of_pos (mul_pos hl.rpos hw.toSector.pos)]
  refine div_le_div_of_nonneg_right
    ((abs_add_le ..).trans ((add_le_add (right_le hu hm hl hh hw)
      (left_le hu hm hl hh hw hd)).trans ?_)) (mul_nonneg hl.rpos.le hw.toSector.pos.le)
  linarith only [mul_nonneg hh.le (charge_pos ψ h r τ t)]

end Ribbon
end Moat
