module

public import Moat.Slant

/-! # Support of the angular residual under nested anisotropic shifts
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l P Q : Site L} {d r t h u v x y z : ℝ}


variable {a b : ℝ} {w z : Site L}

def Seen (r : ℝ) (P : Site L) := 2*r ≤ gap P 0 ∧ gap P 0 ≤ 72*r

omit [NeZero L] in
theorem Seen.ring (h : Seen r P) (hr : 0 < r) : RingAt r P :=
  ⟨by linarith only [h.1,hr],by linarith only [h.2,hr]⟩

theorem Seen.pushed (h : Seen r P) (hd : radii d r)
    (hw : Move d a w) (ha : a ≤ d*r) (hz : Move d b z) (hb : b ≤ d*r) :
    RingAt r (P+w+z) := by
  have h₁ := hw.gap hd ha P
  have h₂ := hz.gap hd hb (P+w)
  have h₃ := gap_tri (P+w+z) (P+w) P
  constructor <;> linarith only [h₁,h₂,h₃,gap_tri (P+w+z) P 0,gap_tri P (P+w+z) 0,
    gap_comm P (P+w+z),h.1,h.2,hd.2.2.1]

omit [NeZero L] in
theorem no_move (d : ℝ) : Move d 0 (0:Site L) := by
  simp [Move,angle]

theorem Seen.single (h : Seen r P) (hd : radii d r) (hw : Move d a w) (ha : a ≤ d*r) :
    RingAt r (P+w) := by
  simpa only [add_zero] using h.pushed hd hw ha (no_move d) (mul_pos hd.1 hd.2.2.1).le

theorem Seen.active (h : Seen r P) (hd : radii d r)
    (hw : Move d a w) (ha : a ≤ d*r) (hz : Move d b z) (hb : b ≤ d*r)
    (he : lift d r (P+w+z) ≠ 0) : narrow d r P := by
  have hh := h.pushed hd hw ha hz hb
  have hx := (pair_active hd.1 he).1
  rw [abs_div,abs_of_pos (denom_pos hd.2.2.1 _),div_le_iff₀ (denom_pos hd.2.2.1 _)] at hx
  have hu : denom r (s (P+w+z).2) ≤ 100*r := max_le hh.upper.2 (by linarith [hd.2.2.1])
  have hw' : |s (P+w).1-s P.1| ≤ a/1000 := (trig_step ..).2.trans hw.1
  have hz' : |s (P+w+z).1-s (P+w).1| ≤ b/1000 := (trig_step ..).2.trans hz.1
  rw [narrow,abs_le]
  constructor <;> linarith only [abs_le.mp hx,mul_le_mul_of_nonneg_left hu hd.1.le,
    abs_le.mp hw',abs_le.mp hz',ha,hb,mul_pos hd.1 hd.2.2.1]

def live (d r t : ℝ) (k l : Site L) :=
  RingAt r (k+l) ∧ Thin (10^6*t) k ∧ |s l.2| ≤ reach d r t

theorem live_of_narrow (h : Seen r (k+l)) (hd : radii d r)
    (hw : Move d a w) (ha : a ≤ d*r) (ha' : a ≤ t)
    (hk : Thin t k) (hl : Thin t l) (he : narrow d r (k+l)) :
    live d r t (k+w) l := by
  have hr := h.ring hd.2.2.1
  have hh : 30000000*d+8*t/r ≤ reach d r t := by
    have ht := (abs_nonneg _).trans hk
    rw [reach]
    linarith only [hd.1,div_nonneg ht hd.2.2.1.le,show 10*t/r=10*(t/r) by ring,
      show 8*t/r=8*(t/r) by ring]
  exact ⟨by rw [add_right_comm]; exact h.single hd hw ha,
    hw.radial hd ha ha' hk ((localize hd hr he hk hl rfl).trans hh),
    (localize hd hr he hl hk (add_comm ..)).trans hh⟩

theorem live_of_product (h : Seen r (k+l)) (hd : radii d r)
    (hw : Move d a w) (ha : a ≤ d*r) (ha' : a ≤ t)
    (hk : Thin t k) (he : near d (k+w) * near d l ≠ 0) :
    live d r t (k+w) l := by
  have hh : 3*d ≤ reach d r t := by
    rw [reach]
    linarith only [hd.1,div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 10)
      ((abs_nonneg _).trans hk)) hd.2.2.1.le]
  have hx : |s (k+w).2| ≤ 2*d := le_of_not_ge fun h =>
    left_ne_zero_of_mul he (shade_off hd.1 h)
  have hy : |s l.2| ≤ 2*d := le_of_not_ge fun h =>
    right_ne_zero_of_mul he (shade_off hd.1 h)
  have hv : |s (k+w).2-s k.2| ≤ d := (trig_step ..).2.trans
    (hw.2.trans ((div_le_iff₀ hd.1).mpr (by
      linarith only [ha,mul_le_mul_of_nonneg_left hd.2.2.2 hd.1.le,sq_nonneg d])))
  refine ⟨by rw [add_right_comm];exact h.single hd hw ha,hw.radial hd ha ha' hk ?_,
    by linarith only [hy,hh,hd.1]⟩
  rw [abs_le]
  constructor <;> linarith only [hh,abs_le.mp hx,abs_le.mp hv]

end Opposite
end Moat
