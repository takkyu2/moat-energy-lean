module

public import Moat.InteriorCount
public import Moat.GridMask
public import Moat.Annular

/-! # Narrow-shell extension using the improved interior row sums
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spectral
open Moat.Dual

variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]

open Moat.Chords

variable {δ d r s σ : ℝ} {ψ : Wave (Site L)} {u : Repulsion} {N : ℕ}
    {M : Family L (Knot δ d) (Knot δ d)}

theorem inner_rows (σ : ℝ) (hδ : 0 < δ) (hd : 0 < d) (hd' : 6*d ≤ δ)
    (hs : 0 < s) (hsd : s ≤ d) (hL : 1 ≤ s * L) (x : Site L) :
    RowBound (packets (focus L σ δ d s) x) (320*(d/√δ)*s) := by
  have hp := volume_pos L
  have he (i : Knot δ d) :
      ∑ k, |focus L σ δ d s i k| ≤ 64*(d/√δ)*s*volume L := by
    have hz (k : Site L) (hk : k ∉ patch L (abscissa i) d s) :
        |focus L σ δ d s i k| = 0 := by
      rw [abs_eq_zero]
      by_contra hn
      unfold focus cut grid at hn
      split at hn
      · exact hk (mem_filter.mpr ⟨by assumption,(gate_active hd hn).2.le⟩)
      · contradiction
    have hh := ((grid_overlap (L := L) σ δ hd).restrict (shell L s)).1 i
    exact (bounded_sum _ hz hh).trans (by rw [one_mul];exact inner_patch hδ (centers i) hd' hs hsd hL)
  have ho : Overlap (focus L σ δ d s) 5 := (grid_overlap σ δ hd).restrict _
  rw [show 320*(d/√δ)*s = 5*(64*(d/√δ)*s*volume L)/volume L by field_simp;ring]
  exact ho.row he (by norm_num) x

def maskMass (ψ : Wave (Site L)) (f : I → Site L → ℝ) := ∑ i, mass ψ (f i)

theorem maskMass_nonneg (ψ : Wave (Site L)) (f : I → Site L → ℝ) :
    0 ≤ maskMass ψ f := sum_nonneg fun _ _ => mass_nonneg ..

theorem cut_smaller (ψ : Wave (Site L)) (f : I → Site L → ℝ) (S : Finset (Site L)) :
    ∑ i, mass ψ (cut S (f i)) ≤ maskMass ψ f := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro k _
  by_cases hk : k ∈ S
  · simp [cut,hk]
  simp only [cut,ite_eq_right hk,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul]
  positivity

theorem mask_tail (ψ : Wave (Site L)) (f : I → Site L → ℝ) (ho : Overlap f 5)
    (hs : 0 < s) :
    maskMass ψ f ≤ ∑ i, mass ψ (cut (shell L s) (f i)) + 5*(kinetic ψ/s^2) := by
  let S := univ \ shell L s
  have he : maskMass ψ f =
      ∑ i, mass ψ (cut (shell L s) (f i)) + ∑ i, mass ψ (cut S (f i)) := by
    rw [maskMass,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mass,mass,mass,←sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ shell L s <;> simp [S,cut,hk]
  rw [he]
  exact add_le_add le_rfl ((ho.cut_mass ψ S).trans (mul_le_mul_of_nonneg_left
    (occ_tail ψ hs fun _ hk => (mem_sdiff.mp hk).2) (by norm_num)))

theorem inner_test (h : State u N ψ) (hm : Free M) (σ : ℝ)
    (hδ : 0 < δ) (hd : 0 < d) (hd' : 6*d ≤ δ) (hr : 0 < r)
    (hL : 1 ≤ r*L) (hrs : r ≤ s) (hsr : s ≤ 4*r) (hsd : s ≤ d)
    {S : Finset (Site L)} (ht : ∀ k ∈ S, k ∉ shell L r) :
    |rect (model ψ M (grid σ) (grid σ)) S (shell L s)| ≤
      120*√(d/√δ)*cost ψ r + 5*√(kinetic ψ*maskMass ψ (I := Knot δ d) (grid σ))/r := by
  have hv := volume_pos L
  have he := kinetic_nonneg ψ
  have ho : Overlap (I := Knot δ d) (L := L) (grid σ) 5 := grid_overlap _ _ hd
  have hn := cut_smaller ψ (I := Knot δ d) (grid σ) (shell L s)
  have hm' := maskMass_nonneg ψ (I := Knot δ d) (grid σ)
  have hs := (ho.cut_mass ψ S).trans
    (mul_le_mul_of_nonneg_left (occ_tail ψ hr ht) (by norm_num))
  have hx := inner_rows σ hδ hd hd' (hr.trans_le hrs) hsd
    (hL.trans (mul_le_mul_of_nonneg_right hrs (Nat.cast_nonneg _)))
  have hy := hm.probe_le h.unit (fun i => cut S (grid σ i)) _ (by have := hr.trans_le hrs;positivity) hx
  rw [model_rect]
  refine le_of_sq_le_sq ?_ (by unfold cost;positivity)
  rw [sq_abs,tracePair]
  have hg : 2 * (320 * (d/√δ) * s) * volume L + (∑ j, mass ψ (focus L σ δ d s j)) ≤
      2560 * (d/√δ) * r * volume L + maskMass ψ (I := Knot δ d) (grid σ) := by
    apply add_le_add _ hn
    linarith only [mul_le_mul_of_nonneg_right hsr (show 0 ≤ d/√δ * volume L by positivity)]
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
    show 0 ≤ kinetic ψ*maskMass ψ (I := Knot δ d) (grid σ)*√δ by positivity]

theorem inner_step (h : State u N ψ) (hm : Free M) (σ : ℝ)
    (hk : Symmetric (model ψ M (grid σ) (grid σ))) (hδ : 0 < δ) (hd : 0 < d)
    (hd' : 6*d ≤ δ) (hr : 0 < r) (hL : 1 ≤ r*L) (hrs : r ≤ s) (hsr : s ≤ 4*r)
    (hsd : s ≤ d) :
    |level (model ψ M (grid σ) (grid σ)) s - level (model ψ M (grid σ) (grid σ)) r| ≤
      240*√(d/√δ)*cost ψ r + 10*√(kinetic ψ*maskMass ψ (I := Knot δ d) (grid σ))/r := by
  have ht : ∀ k ∈ shell L s \ shell L r, k ∉ shell L r := fun k hk => (mem_sdiff.mp hk).2
  rw [level,level,rect_diff _ (shell_mono L hrs),hk.transpose (shell L r)]
  refine (abs_add_le ..).trans ?_
  exact (add_le_add (inner_test h hm σ hδ hd hd' hr hL hrs hsr hsd ht)
    (inner_test h hm σ hδ hd hd' hr hL le_rfl (by linarith) (hrs.trans hsd) ht)).trans_eq
    (by ring)

theorem inner_telescope (h : State u N ψ) (hm : Free M) (σ : ℝ)
    (hk : Symmetric (model ψ M (grid σ) (grid σ))) (hδ : 0 < δ) (hd : 0 < d)
    (hd' : 6*d ≤ δ) (hr : 0 < r) (hL : 1 ≤ r*L) (hrs : r ≤ s) (hsd : s ≤ d) :
    |level (model ψ M (grid σ) (grid σ)) s - level (model ψ M (grid σ) (grid σ)) r| ≤
      480*√(d/√δ)*cost ψ r + 20*√(kinetic ψ*maskMass ψ (I := Knot δ d) (grid σ))/r := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (s/r) (by norm_num : (1:ℝ) < 4)
  rw [div_lt_iff₀ hr] at hj
  induction j generalizing r with
  | zero =>
    rw [pow_zero,one_mul] at hj
    exact False.elim (not_lt_of_ge hrs hj)
  | succ j ih =>
    have hc : 0 ≤ √(d/√δ)*cost ψ r := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    have hh : 0 ≤ √(kinetic ψ*maskMass ψ (I := Knot δ d) (grid σ))/r := by positivity
    rcases le_total s (4*r) with ht | ht
    · exact (inner_step h hm σ hk hδ hd hd' hr hL hrs ht hsd).trans (by
        simp only [div_eq_mul_inv] at hh hc ⊢
        linarith only [hc,hh])
    rw [pow_succ,mul_assoc] at hj
    have he := ih (by positivity : 0 < 4*r) (by linarith) ht hj
    have hstep := inner_step h hm σ hk hδ hd hd' hr hL (by linarith : r ≤ 4*r) le_rfl (ht.trans hsd)
    have hx : cost ψ (4*r) = cost ψ r / 2 := by
      rw [cost,cost,show volume L * kinetic ψ / (4*r) = (volume L * kinetic ψ / r) / 2^2 by ring,
        Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hx] at he
    refine (abs_sub_le _ (level (model ψ M (grid σ) (grid σ)) (4*r)) _).trans
      ((add_le_add he hstep).trans ?_)
    rw [show 20*√(kinetic ψ*maskMass ψ (I := Knot δ d) (grid σ))/(4*r) = 5*√(kinetic ψ*maskMass ψ (I := Knot δ d) (grid σ))/r by ring]
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]

omit [NeZero L] in
theorem absorb {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) (r : ℝ) :
    40 * √(T*B)/r ≤ B/2 + 800*(T/r^2) := by
  have he : (√B - 40*√T/r)^2 =
      B - 2*(40*√(T*B)/r) + 1600*(T/r^2) := by
    rw [sub_sq,div_pow,mul_pow,sq_sqrt hB,sq_sqrt hT,sqrt_mul hT]
    ring
  linarith only [he,sq_nonneg (√B - 40*√T/r)]

end Spectral
end Moat
