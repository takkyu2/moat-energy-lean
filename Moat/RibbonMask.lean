module

public import Moat.RibbonProbe

/-! # Radial factors attached to the two angular windows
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

structure Arm (r τ : ℝ) (f : Site L → ℝ) : Prop where
  size : ∀ k, |f k| ≤ 1
  active : ∀ k, f k ≠ 0 → |s k.2| ≤ 16*τ
  move : ∀ k q, |f k-f q| ≤ 50*gap k q/r

def signed (f : Site L → ℝ) (k : Site L) := f k*s k.1

def quotient (m : Site L → ℝ) (τ : ℝ) (k : Site L) := m k * (τ/s k.2)

def tick (f : Site L → ℝ) (k : Site L) := f k*G k

omit [NeZero L] in
theorem add_sign (hr : 0 < r) (hr' : r ≤ 1)
    (hf : ∀ k, |f k| ≤ 1) (ha : ∀ k, f k ≠ 0 → |s k.2| ≤ 16*τ)
    (he : ∀ k q, |f k-f q| ≤ 20*gap k q/r) :
    Arm r τ (signed f) := by
  refine ⟨fun k => ?_,fun _ h => ha _ (left_ne_zero_of_mul h),?_⟩
  · rw [signed,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (s_range _)).trans (hf k)
  intro k q
  have h₁ : |s k.1-s q.1| ≤ gap k q :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (step_nonneg ..))
  rw [signed,signed]
  refine (abs_sub_le _ (f k*s q.1) _).trans ?_
  rw [←mul_sub,←sub_mul,abs_mul,abs_mul]
  refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hf k)).trans h₁)
    ((mul_le_of_le_one_right (abs_nonneg _) (s_range _)).trans (he k q))).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hr' (gap_nonneg k q),gap_nonneg k q]

theorem arms (hw : Window r d τ Z f m) (hd : d ≤ τ) :
    Arm r τ f ∧ Arm r τ (signed f) := by
  have he (k : Site L) (hk : f k ≠ 0) : |s k.2| ≤ 16*τ := by
    linarith only [hw.axis k hk,hd,hw.toSector.pos]
  have hh (k q : Site L) {A : ℝ} (h : 10 ≤ A) : |f k-f q| ≤ A*gap k q/r :=
    (hw.inner.2.2 k q).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (gap_nonneg ..)) hw.window.1.le)
  exact ⟨⟨hw.inner.bound,he,fun k q => hh k q (by norm_num)⟩,
    add_sign hw.window.1 (hw.small.trans hw.top) hw.inner.bound he
      (fun k q => hh k q (by norm_num))⟩

theorem quot_one (hw : Window r d τ Z f m) (k : Site L) (hk : m k ≠ 0) :
    |τ/s k.2| ≤ 1 := by
  have he := (hw.other k hk).1
  rw [abs_div,abs_of_pos hw.toSector.pos]
  exact (div_le_one (hw.toSector.pos.trans_le he)).mpr he

theorem quot_move (hw : Window r d τ Z f m) (k q : Site L) :
    |quotient m τ k-quotient m τ q| ≤ 20*gap k q/r := by
  have ht := hw.toSector.pos
  have hr := hw.window.1
  have h₀ : 10*gap k q/r ≤ 20*gap k q/r :=
    div_le_div_of_nonneg_right (by linarith only [gap_nonneg k q]) hr.le
  by_cases hk : m k = 0
  · by_cases hq : m q = 0
    · simp only [quotient,hk,hq,zero_mul,sub_self,abs_zero]
      have := gap_nonneg k q
      positivity
    rw [quotient,quotient,hk,zero_mul,zero_sub,abs_neg,abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (quot_one hw _ hq)).trans ?_
    simpa only [hk,zero_sub,abs_neg] using (hw.outer.2.2 k q).trans h₀
  rw [quotient,quotient]
  refine (abs_sub_le _ (m q*(τ/s k.2)) _).trans ?_
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
  refine (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (quot_one hw _ hk)).trans
    (hw.outer.2.2 k q)) (show |m q| * |τ/s k.2-τ/s q.2| ≤ gap k q/r from ?_)).trans ?_
  swap
  · rw [←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [gap_nonneg k q]) hr.le
  by_cases hq : m q = 0
  · rw [hq,abs_zero,zero_mul]
    exact div_nonneg (gap_nonneg ..) hr.le
  refine (mul_le_of_le_one_left (abs_nonneg _) (hw.outer.bound _)).trans ?_
  have h₁ := (hw.other _ hk).1
  have h₂ := (hw.other _ hq).1
  rw [div_sub_div _ _ (abs_pos.mp (ht.trans_le h₁)) (abs_pos.mp (ht.trans_le h₂)),
    mul_comm (s k.2) τ,←mul_sub,abs_div,abs_mul,abs_mul,abs_of_pos ht,abs_sub_comm]
  have hx := mul_le_mul_of_nonneg_left (sine_gap k q) ht.le
  refine (div_le_div_of_nonneg_right hx (by positivity)).trans ?_
  refine (div_le_div_of_nonneg_left (mul_nonneg ht.le (gap_nonneg ..)) (by positivity)
    (mul_le_mul h₁ h₂ ht.le (abs_nonneg _))).trans ?_
  rw [mul_div_mul_left _ _ ht.ne']
  exact div_le_div_of_nonneg_left (gap_nonneg ..) hr hw.small

theorem quotients (hw : Window r d τ Z f m) :
    Arm r τ (quotient m τ) ∧ Arm r τ (signed (quotient m τ)) := by
  have he (k : Site L) : |quotient m τ k| ≤ 1 := by
    by_cases hk : m k = 0
    · simp [quotient,hk]
    rw [quotient,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (quot_one hw k hk)).trans (hw.outer.bound _)
  have ha (k : Site L) (hk : quotient m τ k ≠ 0) :
      |s k.2| ≤ 16*τ := (hw.other _ (left_ne_zero_of_mul hk)).2
  have hh (k q : Site L) : |quotient m τ k-quotient m τ q| ≤ 50*gap k q/r :=
    (quot_move hw k q).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (gap_nonneg ..)) hw.window.1.le)
  exact ⟨⟨he,ha,hh⟩,add_sign hw.window.1 (hw.small.trans hw.top) he ha (quot_move hw)⟩

omit [NeZero L] in
theorem Arm.shift (hf : Arm r τ f) (hy : Blur τ a Y) (hz : z ∈ Y)
    (hh : f (k+z) ≠ 0) : |G (k+z)-G k| ≤ 20*a := by
  have ht := hy.theta
  have ha := hy.size
  have he := components ht ((dist_comm τ k (k+z)).le.trans (hy.shift _ hz _))
  have hx : |c k.1-c (k+z).1| ≤ a := (le_add_of_nonneg_right (abs_nonneg _)).trans he.1
  have hb : a/τ ≤ τ := (div_le_iff₀ ht).mpr (by linarith only [hy.small])
  have hv : |c k.2-c (k+z).2| ≤ 17*a := by
    exact (cos_diff ..).trans ((mul_le_mul he.2 (add_le_add (hf.active _ hh) (he.2.trans hb))
      (add_nonneg (abs_nonneg _) (step_nonneg ..)) (by positivity)).trans_eq (by field_simp;ring))
  rw [abs_sub_comm,G,G,sub_sub_sub_cancel_right,add_sub_add_comm]
  exact ((abs_add_le ..).trans (add_le_add hx hv)).trans (by linarith only [ha])

omit [NeZero L] in
theorem Arm.tick_le (hf : Arm r τ f) (k : Site L) : |tick f k| ≤ height k := by
  rw [tick,abs_mul,abs_G]
  exact mul_le_of_le_one_left (height_nonneg _) (hf.size k)

omit [NeZero L] in
theorem Arm.step (hf : Arm r τ f) (hy : Blur τ a Y) (hz : z ∈ Y)
    (hr : 0 < r) (k : Site L) :
    |Relay.step f z k| ≤ 50*(a/(r*τ)) := by
  rw [Relay.step,abs_sub_comm]
  exact (hf.move _ _).trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gap_le hy.theta hy.top (hy.shift _ hz _)) (by norm_num))
      hr.le).trans_eq (by ring))

omit [NeZero L] in
theorem Arm.tick_step (hf : Arm r τ f) (hy : Blur τ a Y) (hz : z ∈ Y)
    (hr : 0 < r) (hk : height k ≤ r*τ) : |Relay.step (tick f) z k| ≤ 70*a := by
  have ht := hy.theta
  have ha := hy.size
  rw [Relay.step,tick,tick]
  refine (abs_sub_le _ (f (k+z)*G k) _).trans ?_
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul,abs_G]
  have h₁ := mul_le_mul (hf.step hy hz hr k) hk (height_nonneg _) (by positivity)
  rw [Relay.step,mul_assoc,div_mul_cancel₀ _ (by positivity)] at h₁
  by_cases he : f (k+z) = 0
  · rw [he] at h₁ ⊢
    rw [abs_zero,zero_mul,add_zero]
    linarith only [h₁,ha]
  rw [abs_sub_comm (G k)]
  exact (add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _) (hf.size _)).trans
    (hf.shift hy hz he))).trans_eq (by ring)

end Ribbon
end Moat
