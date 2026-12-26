module

public import Moat.SideGrid
public import Moat.SideCells
public import Moat.InnerRows

/-! # Row sums and enlargement of radial cutoffs for the sine windows
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Side
open Moat.Chords Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v : ℝ}


open Moat.Spectral Moat.Dual
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R : Finset (Site L)}
    {a b c e r h : ℝ}

variable {M : Family L (CenterIndex d) (CenterIndex d)}


theorem face_rows (σ : ℝ) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (ht : 0 < t) (htd : t ≤ d) (hL : 1 ≤ t * L) (x : Site L) :
    RowBound (packets (beams L σ d t) x) (320*d*t) := by
  have hp := volume_pos L
  have he (i : CenterIndex d) :
      ∑ k, |beams L σ d t i k| ≤ 64*d*t*volume L := by
    have hz (k : Site L) (hk : k ∉ cell L (point i) (2*d) t) :
        |beams L σ d t i k| = 0 := by
      rw [abs_eq_zero]
      by_contra hn
      unfold beams cut panels at hn
      split at hn
      · have hh := (panel_active hd hn).2
        have hy := abs_le.mp (good i).2
        exact hk (mem_filter.mpr ⟨by assumption,abs_le.mpr
          (by constructor <;> linarith only [hy,abs_lt.mp hh,hd']),hh.le⟩)
      · contradiction
    have hh := ((panels_overlap (L:=L) σ hd).restrict (shell L t)).1 i
    refine (bounded_sum _ hz hh).trans ?_
    rw [one_mul]
    refine (cell_card _ ht (by linarith) hL (by linarith)).trans ?_
    linarith only [show 0 ≤ d*t*volume L by positivity]
  have ho : Overlap (beams L σ d t) 5 := (panels_overlap σ hd).restrict _
  rw [show 320*d*t = 5*(64*d*t*volume L)/volume L by field_simp;ring]
  exact ho.row he (by norm_num) x

variable {s : ℝ}

theorem face_test (h : State rep N ψ) (hm : Free M) (σ : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (hr : 0 < r)
    (hL : 1 ≤ r*L) (hrs : r ≤ s) (hsr : s ≤ 4*r) (hsd : s ≤ d)
    {S : Finset (Site L)} (ht : ∀ k ∈ S, k ∉ shell L r) :
    |rect (model ψ M (panels σ) (panels σ)) S (shell L s)| ≤
      120*√d*cost ψ r + 5*√(kinetic ψ*maskMass ψ (I := CenterIndex d) (panels σ))/r := by
  have hv := volume_pos L
  have he := kinetic_nonneg ψ
  have ho : Overlap (I := CenterIndex d) (L := L) (panels σ) 5 := panels_overlap _ hd
  have hn := cut_smaller ψ (I := CenterIndex d) (panels σ) (shell L s)
  have hm' := maskMass_nonneg ψ (I := CenterIndex d) (panels σ)
  have hs := (ho.cut_mass ψ S).trans
    (mul_le_mul_of_nonneg_left (occ_tail ψ hr ht) (by norm_num))
  have hx := face_rows σ hd hd' (hr.trans_le hrs) hsd
    (hL.trans (mul_le_mul_of_nonneg_right hrs (Nat.cast_nonneg _)))
  have hy := hm.probe_le h.unit (fun i => cut S (panels σ i)) _ (by have := hr.trans_le hrs;positivity) hx
  rw [model_rect]
  refine le_of_sq_le_sq ?_ (by unfold cost;positivity)
  rw [sq_abs,tracePair]
  have hg : 2 * (320 * d * s) * volume L + (∑ j, Spectral.mass ψ (beams L σ d s j)) ≤
      2560 * d * r * volume L + maskMass ψ (I := CenterIndex d) (panels σ) := by
    apply add_le_add _ hn
    linarith only [mul_le_mul_of_nonneg_right hsr (show 0 ≤ d * volume L by positivity)]
  refine hy.trans ((mul_le_mul hs hg (by
    have := hr.trans_le hrs
    exact add_nonneg (by positivity) (sum_nonneg fun _ _ => mass_nonneg ..))
    (by positivity)).trans ?_)
  have hh (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a^2+b^2 ≤ (a+b)^2 := by
    nlinarith only [mul_nonneg ha hb]
  refine le_trans ?_ (hh _ _ (by unfold cost;positivity) (by positivity))
  rw [cost,mul_pow,mul_pow,div_pow,mul_pow,sq_sqrt (by positivity),
    sq_sqrt (by positivity),sq_sqrt (by positivity)]
  field_simp
  nlinarith [show 0 ≤ kinetic ψ * d * r * volume L by positivity,
    show 0 ≤ kinetic ψ*maskMass ψ (I := CenterIndex d) (panels σ) by positivity]

theorem face_step (h : State rep N ψ) (hm : Free M) (σ : ℝ)
    (hk : Symmetric (model ψ M (panels σ) (panels σ))) (hd : 0 < d)
    (hd' : d ≤ 1/1000) (hr : 0 < r) (hL : 1 ≤ r*L) (hrs : r ≤ s) (hsr : s ≤ 4*r)
    (hsd : s ≤ d) :
    |level (model ψ M (panels σ) (panels σ)) s - level (model ψ M (panels σ) (panels σ)) r| ≤
      240*√d*cost ψ r + 10*√(kinetic ψ*maskMass ψ (I := CenterIndex d) (panels σ))/r := by
  have ht : ∀ k ∈ shell L s \ shell L r, k ∉ shell L r := fun k hk => (mem_sdiff.mp hk).2
  rw [level,level,rect_diff _ (shell_mono L hrs),hk.transpose (shell L r)]
  refine (abs_add_le ..).trans ?_
  exact (add_le_add (face_test h hm σ hd hd' hr hL hrs hsr hsd ht)
    (face_test h hm σ hd hd' hr hL le_rfl (by linarith) (hrs.trans hsd) ht)).trans_eq
    (by ring)

theorem face_telescope (h : State rep N ψ) (hm : Free M) (σ : ℝ)
    (hk : Symmetric (model ψ M (panels σ) (panels σ))) (hd : 0 < d)
    (hd' : d ≤ 1/1000) (hr : 0 < r) (hL : 1 ≤ r*L) (hrs : r ≤ s) (hsd : s ≤ d) :
    |level (model ψ M (panels σ) (panels σ)) s - level (model ψ M (panels σ) (panels σ)) r| ≤
      480*√d*cost ψ r + 20*√(kinetic ψ*maskMass ψ (I := CenterIndex d) (panels σ))/r := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (s/r) (by norm_num : (1:ℝ) < 4)
  rw [div_lt_iff₀ hr] at hj
  induction j generalizing r with
  | zero =>
    rw [pow_zero,one_mul] at hj
    exact False.elim (not_lt_of_ge hrs hj)
  | succ j ih =>
    have hc : 0 ≤ √d*cost ψ r := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    have hh : 0 ≤ √(kinetic ψ*maskMass ψ (I := CenterIndex d) (panels σ))/r := by positivity
    rcases le_total s (4*r) with ht | ht
    · exact (face_step h hm σ hk hd hd' hr hL hrs ht hsd).trans (by
        simp only [div_eq_mul_inv] at hh hc ⊢
        linarith only [hc,hh])
    rw [pow_succ,mul_assoc] at hj
    have he := ih (by positivity : 0 < 4*r) (by linarith) ht hj
    have hstep := face_step h hm σ hk hd hd' hr hL (by linarith : r ≤ 4*r) le_rfl (ht.trans hsd)
    have hx : cost ψ (4*r) = cost ψ r / 2 := by
      rw [cost,cost,show volume L * kinetic ψ / (4*r) = (volume L * kinetic ψ / r) / 2^2 by ring,
        Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hx] at he
    refine (abs_sub_le _ (level (model ψ M (panels σ) (panels σ)) (4*r)) _).trans
      ((add_le_add he hstep).trans ?_)
    rw [show 20*√(kinetic ψ*maskMass ψ (I := CenterIndex d) (panels σ))/(4*r) = 5*√(kinetic ψ*maskMass ψ (I := CenterIndex d) (panels σ))/r by ring]
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]

end Side
end Moat
