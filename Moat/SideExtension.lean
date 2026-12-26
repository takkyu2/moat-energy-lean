module

public import Moat.SideWeight
public import Moat.ChordExtension

/-! # An extension with smaller cost for transverse pairs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Side
open Moat.Chords Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v : ℝ}


omit [NeZero L] in
theorem panel_step (hσ : σ^2=1) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hu : Good d u) (hk : Thin t k) (hk' : Thin t k') (hg : gap k k' ≤ t) :
    |panel σ d u k - panel σ d u k'| ≤ 4*t/d := by
  have ht := (gap_nonneg ..).trans hg
  by_cases hp : t ≤ 1/100
  · have hx : |σ * s k.1 - σ * s k'.1| ≤ t := by
      rw [←mul_sub,abs_mul,show |σ| = 1 by simpa [hσ] using (sqrt_sq_eq_abs σ).symm,one_mul]
      exact (le_trans (le_add_of_nonneg_left (abs_nonneg _))
        (le_add_of_nonneg_right (step_nonneg ..))).trans hg
    have hy : |s k.2-s k'.2| ≤ t :=
      (le_trans (le_add_of_nonneg_left (abs_nonneg _))
        (le_add_of_nonneg_left (step_nonneg ..))).trans hg
    by_cases ha : 0 < σ*s k.1 ∧ 0 < σ*s k'.1
    · rw [panel,panel,ite_eq_left ha.1,ite_eq_left ha.2]
      exact (psi_lip hd ..).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by norm_num)) hd.le)
    have he : panel σ d u k = 0 := by
      by_contra hn
      have he := (face_of_panel hσ hd hd' hu hp hk hn).1.1
      exact ha ⟨by linarith,by linarith [abs_le.mp hx]⟩
    have he' : panel σ d u k' = 0 := by
      by_contra hn
      have he := (face_of_panel hσ hd hd' hu hp hk' hn).1.1
      exact ha ⟨by linarith [abs_le.mp hx],by linarith⟩
    rw [he,he',sub_zero,abs_zero]
    positivity
  refine ((abs_sub ..).trans (add_le_add (panel_bound ..) (panel_bound ..))).trans ?_
  rw [le_div_iff₀ hd]
  linarith

omit [NeZero L] in
theorem pattern_step (hσ : σ^2=1) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hu : Good d u) (hv : Good d v) (hk : Thin t k) (hk' : Thin t k')
    (hg : gap k k' ≤ t) (l : Site L) :
    |pattern σ d u v k l - pattern σ d u v k' l| ≤ 4*t/d := by
  have hx := (gap_nonneg ..).trans hg
  have he := mul_le_mul (panel_step hσ hd hd' hu hk hk' hg)
    (panel_bound σ d v l) (abs_nonneg _) (by positivity)
  have hf := mul_le_mul (panel_bound σ d u l)
    (panel_step hσ hd hd' hv hk hk' hg) (abs_nonneg _) (by norm_num)
  rw [←abs_mul,abs_le] at he hf
  rw [pattern,pattern,abs_le]
  constructor <;> linarith only [he,hf]

def rate (d u v : ℝ) := 2000000/(d*span d u v)

omit [NeZero L] in
theorem rate_pos (hd : 0 < d) (u v : ℝ) : 0 < rate d u v := by
  unfold rate span
  positivity

omit [NeZero L] in
theorem panel_nonneg (σ d u : ℝ) (k : Site L) : 0 ≤ panel σ d u k := by
  unfold panel
  split
  · exact (Window.shape _).1
  · exact le_rfl

theorem pattern_compatible (hσ : σ^2=1) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hu : Good d u) (hv : Good d v) :
    Compatible (L:=L) (rate d u v) (pattern σ d u v) := by
  refine ⟨fun k l => ?_,fun k l k' l' => ?_⟩
  · exact div_nonneg (add_nonneg (mul_nonneg (panel_nonneg ..) (panel_nonneg ..))
      (mul_nonneg (panel_nonneg ..) (panel_nonneg ..))) (by norm_num)
  let t := radius k l + radius k' l' + gap (k+l) (k'+l')
  have hx := gap_nonneg (k+l) (k'+l')
  have ha := height_nonneg k
  have hb := height_nonneg l
  have hc := height_nonneg k'
  have he := height_nonneg l'
  have ht : 0 ≤ t := by unfold t radius;linarith only [ha,hb,hc,he,hx]
  change _ ≤ rate d u v * t
  let w := k+l + -l'
  have hw : gap w k' ≤ 2*gap (k+l) (k'+l') := by
    simpa only [add_neg_cancel_right] using gap_shift (k+l) (k'+l') (-l')
  have hg : gap w k' ≤ 3*t := by unfold t radius;linarith only [ha,hb,hc,he,hx,hw]
  have hk : Thin (3*t) k := by
    change height k ≤ _
    unfold t radius;linarith only [ha,hb,hc,he,hx]
  have hl : Thin (3*t) l := by
    change height l ≤ _
    unfold t radius;linarith only [ha,hb,hc,he,hx]
  have hw' : Thin (3*t) w := by
    change height w ≤ _
    unfold t radius;linarith only [ha,hb,hc,he,hx,hw,change_g w k']
  have hk' : Thin (3*t) k' := by
    change height k' ≤ _
    unfold t radius;linarith only [ha,hb,hc,he,hx]
  have hl' : Thin (3*t) l' := by
    change height l' ≤ _
    unfold t radius;linarith only [ha,hb,hc,he,hx]
  have h₁ := fixed_pair hσ hd hd' hu hv (by positivity)
    hk hl hw' hl' (by dsimp only [w];abel)
  have h₂ := pattern_step hσ hd hd' hu hv hw' hk' hg l'
  have hs := span_bounds hd hd' hu hv
  have hp := hd.trans_le hs.1
  rw [rate,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hd] at h₂
  linarith only [h₁,ht,mul_le_mul h₂ hs.2 hp.le (by positivity),
    mul_le_mul_of_nonneg_right
      (abs_sub_le (pattern σ d u v k l) (pattern σ d u v w l') (pattern σ d u v k' l'))
      (show 0 ≤ d*span d u v by positivity)]

end Side
end Moat
