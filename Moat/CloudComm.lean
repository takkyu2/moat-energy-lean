module

public import Moat.CloudShift
public import Moat.RecordPair

/-! # The filtered creation commutator for a shell of arbitrary radial thickness
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Cloud
open Moat.Chords Moat.Spectral Moat.Across Moat.Aperture Moat.Localized
variable {L : ℕ} [NeZero L] {Z Y : Finset (Site L)} {d t r a b : ℝ}
    {k l q z : Site L} {f g : Site L → ℝ}


open Moat.Record
variable {v : Site L → Ink L}

theorem channel_eq (f : Site L → ℝ) (x y : Site L) :
    overlap (channel f x) (channel f y) =
      ∑ q, 2 * outer q x y * ((f q:ℂ) * (f q:ℂ)) := by
  have he := overlap_frequencies (fun _ : Unit => f) x y () ()
  simp only [frequencies,Dual.copy,Color.flat_same] at he
  rw [channel,channel,Color.flat_same]
  exact he

theorem charge_eq (f : Site L → ℝ) (κ : Site L → ℝ) (v : Site L → Ink L) :
    Guard.commBill κ (channel f) v =
      ∑ q, 2 * (f q)^2 * ‖fourier (fun y => (κ y:ℂ) • v y) q‖^2 := by
  simp only [Guard.commBill,channel_eq,sum_mul,Complex.re_sum,←outer_form,mul_sum]
  conv => lhs;arg 2;ext x;rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [←Complex.re_ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow]
  congr 1
  ring

theorem charge_le (hZ : Reflects Z) (hY : Reflects Y)
    (hz : 0 < (Z.card:ℝ)) (hs : Z ⊆ disk L r) (hc : frac Y ≤ a*frac Z)
    (ht : 0 < t) (htr : t ≤ r) (ht' : t ≤ 1/100) (hl : 1 ≤ t*L)
    (hf : UnitMask f) (he : ∀ k, f k ≠ 0 → k ∈ shell L t)
    (hb : 0 ≤ b) (hv : ∀ y, ‖v y‖^2 ≤ b) (x : Site L) :
    Guard.commBill (K Z Y x) (channel f) v ≤ 192*r*t*a*b := by
  rw [charge_eq,←sum_subset (subset_univ (shell L t)) (by
    intro k _ hk
    rw [show f k = 0 from by_contra fun hn => hk (he k hn)]
    ring)]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left
    (K_spectrum hZ hY hz hs hc ht htr ht' hl v hb hv x)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact mul_le_of_le_one_right (by norm_num)
    ((pow_le_pow_left₀ (hf k).1 (hf k).2 2).trans_eq (one_pow _))

variable {I : Type} [Fintype I] {B : Site L → I → (Bool × Site L) → ℂ} {c : ℝ}

theorem filtered_bound (hZ : Reflects Z) (hY : Reflects Y)
    (hz : 0 < (Z.card:ℝ)) (hs : Z ⊆ disk L r) (hcov : Covers Y Z) (ha : 0 ≤ a)
    (hc : frac Y ≤ a*frac Z) (ht : 0 < t) (htr : t ≤ r) (ht' : t ≤ 1/100) (hl : 1 ≤ t*L)
    (hg : UnitMask g) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hb : 0 < b) (hc' : 0 < c) (hf : ∀ y, weight (channel f y) ≤ c)
    (h : ∀ y, Guard.Included (Guard.list b (M Z y) (channel g)) (B y))
    (x : Site L) (φ : Ink L) :
    ‖∑ y, (K Z Y x y:ℂ) • raise (channel g y) (Guard.profile (channel f) B hc' φ y)‖^2 ≤
      (192*r*t*a/c + a^3/b^2)*‖φ‖^2 := by
  have hk := shield hZ hY hz hcov ha hc x
  have hu := Guard.covered hk hc' hb hf h φ
  rw [axial_sum hz] at hu
  refine hu.trans ?_
  rw [add_mul]
  refine add_le_add ?_ le_rfl
  exact (charge_le hZ hY hz hs hc ht htr ht' hl hg he
    (by positivity : 0 ≤ ‖φ‖^2/c) (Guard.pointwise hc' hf φ) x).trans_eq (by ring)

end Cloud
end Moat
