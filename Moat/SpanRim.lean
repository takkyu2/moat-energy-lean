module

public import Moat.SpanDistance

/-! # Locating every competing chord, even when its radial error exceeds the tangency scale
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace SpanPair
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}

open Moat.Opposite
variable {k' l' : Site L} {τ w a b : ℝ}


variable {Q : Site L}

theorem ripples (hr : 0 < r) (hr' : r ≤ 1/10^12) (ht : t ≤ r^2)
    (hk : Thin t k) (hl : Thin t l) (hu : |s k.2| ≤ r/4) (hv : |s l.2| = r)
    (hx : stepDist (k+l).1 Q.1 ≤ r^2) (hy : stepDist (k+l).2 Q.2 ≤ r/100) :
    |s Q.1| ≤ 19*r^2 ∧ r/4 ≤ stepDist Q.2 0 ∧ stepDist Q.2 0 ≤ 6*r := by
  have h₁ : |s k.2| ≤ 2*r := by linarith
  have h₂ : |s l.2| ≤ 2*r := by linarith
  have h₃ : |s (k.1+l.1)| ≤ 18*r^2 :=
    (Seam.sine_pair _ _).1.trans (by linarith only [Seam.support hr (by linarith) ht hk h₁,Seam.support hr (by linarith) ht hl h₂])
  have h₄ := (le_add_of_nonneg_left (abs_nonneg _) : |s (k.1+l.1)-s Q.1| ≤
    stepDist (k+l).1 Q.1).trans hx
  refine ⟨by linarith only [h₃,h₄,abs_sub_abs_le_abs_sub (s Q.1) (s (k.1+l.1)),
    abs_sub_comm (s Q.1) (s (k.1+l.1))],?_⟩
  have hr₀ : r ≤ 1/1000 := by linarith
  have ht₀ : t ≤ r := ht.trans (by nlinarith)
  have hc := (thin_tip hr hr₀ ht₀ hk h₁).1
  have hc' := (thin_tip hr hr₀ ht₀ hl h₂).1
  have h₅ : |s (k.2+l.2)| ≤ r/4+r := (Seam.sine_pair ..).2.trans (add_le_add hu hv.le)
  have h₆ := (le_add_of_nonneg_left (abs_nonneg _) : |s (k.2+l.2)-s Q.2| ≤
    stepDist (k+l).2 Q.2).trans hy
  have h₇ := (le_add_of_nonneg_right (abs_nonneg _) : |c (k.2+l.2)-c Q.2| ≤
    stepDist (k+l).2 Q.2).trans hy
  have hc₀ : 1-3*r ≤ c (k.2+l.2) := by
    rw [c_sum]
    have hh := mul_le_mul hc hc' (by linarith) (by linarith)
    have hs : |s k.2*s l.2| ≤ |s k.2| := by
      rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (s_range _)
    linarith only [hh,hu,abs_le.mp hs,sq_nonneg r,hr]
  have ht' : (1-r)*r ≤ |s (k.2+l.2)| + r/4 := by
    have hh : |c k.2*s l.2| ≤ |s (k.2+l.2)| + |s k.2*c l.2| := by
      rw [(trig_sum ..).2]
      simpa using abs_sub (c k.2*s l.2+s k.2*c l.2) (s k.2*c l.2)
    rw [abs_mul,hv] at hh
    exact (mul_le_mul_of_nonneg_right (hc.trans (le_abs_self _)) hr.le).trans
      (hh.trans (add_le_add le_rfl ((abs_factor ..).trans hu)))
  have ha := abs_abs_sub_abs_le_abs_sub (s (k.2+l.2)) (s Q.2)
  rw [base_step]
  constructor <;> linarith only [abs_le.mp (ha.trans h₆),abs_le.mp h₇,h₅,ht',hc₀,
    (abs_le.mp (c_range Q.2)).2,hr,mul_le_mul_of_nonneg_left hr₀ hr.le]

theorem rim (hr : 0 < r) (ht : t ≤ r^2) (hk : Thin t k) (hl : Thin t l)
    (hu : |s k.2| ≤ r/4) (hv : |s l.2| = r)
    (hx : stepDist (k+l).1 (k'+l').1 ≤ r^2)
    (hy : stepDist (k+l).2 (k'+l').2 ≤ r/100)
    (ha : 0 < a) (hk' : Thin a k') (hl' : Thin a l') :
    |s k'.2| ≤ 10^12*r + 100*a/r := by
  by_cases he : r ≤ 1/10^12
  · let P := k'+l'
    obtain ⟨hp,ha',hb'⟩ := ripples hr he ht hk hl hu hv hx hy
    change |s P.1| ≤ 19*r^2 at hp
    have hc := Seam.roundoff P.1
    rcases le_total (c P.1) 0 with h|h
    · rw [abs_of_nonpos h] at hc
      have hh : Seam.width P.1 ≤ 100*r^2 := by unfold Seam.width;linarith only [hp,hc,sq_nonneg r]
      refine (Seam.localize_tip hh hk' hl' hr ha).trans ?_
      rw [←sub_le_iff_le_add',le_div_iff₀ hr]
      linarith only [sq_nonneg (r-√a),sq_sqrt ha.le,sq_nonneg r,ha]
    rw [abs_of_nonneg h] at hc
    have hh : RingAt (r/5) P := by
      unfold RingAt gap
      rw [Prod.fst_zero,Prod.snd_zero,base_step]
      change r/4 ≤ stepDist P.2 0 at ha'
      change stepDist P.2 0 ≤ 6*r at hb'
      constructor <;> linarith only [hp,ha',hb',hc,mul_le_mul_of_nonneg_left he hr.le,
        hr,(abs_le.mp (c_range P.1)).2,abs_nonneg (s P.1)]
    have hh' : narrow r (r/5) P := by unfold narrow;linarith only [hp,sq_nonneg r]
    have hr' : radii r (r/5) := ⟨hr,by linarith,by positivity,by linarith⟩
    refine (localize hr' hh hh' hk' hl' rfl).trans ?_
    field_simp
    linarith only [sq_nonneg r,ha]
  linarith only [he,s_range k'.2,show 0 ≤ 100*a/r by positivity]

end SpanPair
end Moat
