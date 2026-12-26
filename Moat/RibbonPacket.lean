module

public import Moat.RibbonMask

/-! # Normalized derivative packets and their finite translates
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


def tip (r : ℝ) (Z : Finset (Site L)) (g : Site L → ℝ) (i k : Site L) :=
  g k * (r*dy Z (k-i))/√(Z.card:ℝ)

def paid (F : Site L → Site L → ℝ) (i k : Site L) := F i k * G k

def stepVec (F : Site L → Site L → ℝ) (z i k : Site L) := F i k - F i (k+z)

theorem tip_count (hz : Frame r Z) (g : Site L → ℝ) (k : Site L) :
    Few (8000000*Z.card) (fun i => tip r Z g i k) := by
  have he := (((hz.few (k+ey L)).sub (hz.few k)).prod (fun _ => (pitch L)⁻¹)).prod
    (fun _ => g k*r/√(Z.card:ℝ))
  rw [show (4000000:ℝ)*Z.card+4000000*Z.card = 8000000*Z.card by ring] at he
  simpa only [tip,dy,add_sub_right_comm k (ey L),div_eq_mul_inv,mul_left_comm,mul_comm,
    mul_assoc] using he

theorem tip_size (hz : Frame r Z) (hg : Arm r τ g) (i k : Site L) :
    |tip r Z g i k| ≤ 128/√(Z.card:ℝ) := by
  have hr := hz.1
  rw [tip,abs_div,abs_of_nonneg (sqrt_nonneg _),abs_mul,abs_mul,abs_of_pos hr]
  refine div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (by positivity) (hg.size k)).trans ?_) (sqrt_nonneg _)
  exact (mul_le_mul_of_nonneg_left (dy_size hz _) hr.le).trans_eq (mul_div_cancel₀ _ hr.ne')

theorem tip_near (hz : Frame r Z) (hl : 1 ≤ r*L) (he : tip r Z g i k ≠ 0) :
    gap k i ≤ 30*r := by
  have hy : dy Z (k-i) ≠ 0 := fun hn => he (by simp [tip,hn])
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  by_cases hh : Pane.kernel Z (k-i) = 0
  · have hx : Pane.kernel Z (k+ey L-i) ≠ 0 := fun hn => hy (by
      rw [dy,←add_sub_right_comm,hn,hh,sub_self,zero_div])
    have hv := (step_bound L k).trans ((div_le_iff₀ hL).mpr
      (by linarith only [hl]) : (16:ℝ)/L ≤ 16*r)
    linarith only [hz.live hx,gap_tri k (k+ey L) i,gap_comm (k+ey L) k,hv]
  linarith only [hz.live hh,hz.1]

theorem tip_lip (hz : Frame r Z) (hg : Arm r τ g) (i k q : Site L) :
    |tip r Z g i k-tip r Z g i q| ≤ 10^6*(gap k q/r)/√(Z.card:ℝ) := by
  have hr := hz.1
  have hv : gap (k-i) (q-i) ≤ 2*gap k q := by
    simpa only [sub_eq_add_neg] using gap_shift k q (-i)
  rw [tip,tip,←sub_div,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  refine div_le_div_of_nonneg_right ((abs_sub_le _ (g q*(r*dy Z (k-i))) _).trans ?_)
    (sqrt_nonneg _)
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul,abs_of_pos hr,←mul_sub,abs_mul,abs_mul,abs_of_pos hr]
  have hd := (mul_le_mul_of_nonneg_left (dy_size hz (k-i)) hr.le).trans_eq
    (mul_div_cancel₀ _ hr.ne')
  have ha := gap_nonneg k q
  refine (add_le_add (mul_le_mul (hg.move k q) hd (by positivity) (by positivity))
    ((mul_le_of_le_one_left (by positivity) (hg.size _)).trans (mul_le_mul_of_nonneg_left
      (dy_lip hz _ _) hr.le))).trans ?_
  field_simp
  linarith only [hv,ha]

theorem tip_step (hz : Frame r Z) (hg : Arm r τ g) (hy : Blur τ a Y) (he : z ∈ Y)
    (i k : Site L) :
    |stepVec (tip r Z g) z i k| ≤ 10^6*(a/(r*τ))/√(Z.card:ℝ) := by
  rw [stepVec,abs_sub_comm]
  refine (tip_lip hz hg i (k+z) k).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sqrt_nonneg _))
  exact (div_le_div_of_nonneg_right (gap_le hy.theta hy.top (hy.shift z he k))
    hz.1.le).trans_eq (by ring)

theorem paid_step (hz : Frame r Z) (hg : Arm r τ g) (hy : Blur τ a Y)
    (he : z ∈ Y) (hk : height k ≤ r*τ) (i : Site L) :
    |stepVec (paid (tip r Z g)) z i k| ≤ 10^7*a/√(Z.card:ℝ) := by
  have ha := hy.size
  have ht := hy.theta
  have hr := hz.1
  rw [stepVec,paid,paid]
  refine (abs_sub_le _ (tip r Z g i (k+z)*G k) _).trans ?_
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul,abs_G]
  have h₀ := mul_le_mul (tip_step hz hg hy he i k) hk (height_nonneg k) (by positivity)
  rw [stepVec,div_mul_eq_mul_div,mul_assoc,div_mul_cancel₀ _ (by positivity)] at h₀
  have hv : |tip r Z g i (k+z)| * |G k-G (k+z)| ≤ 128/√(Z.card:ℝ)*(20*a) := by
    by_cases hn : g (k+z) = 0
    · rw [tip,hn,zero_mul,zero_div,abs_zero,zero_mul]
      positivity
    rw [abs_sub_comm]
    exact mul_le_mul (tip_size hz hg _ _) (hg.shift hy he hn) (abs_nonneg _) (by positivity)
  refine (add_le_add h₀ hv).trans ?_
  rw [div_mul_eq_mul_div,←add_div]
  exact div_le_div_of_nonneg_right (by linarith only [ha]) (sqrt_nonneg _)

end Ribbon
end Moat
