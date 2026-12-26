module

public import Moat.GridMask
public import Moat.VectorShift
public import Moat.ChordExtension

/-! # Uniform joint support of all components of an extended window mask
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

variable {δ d σ t : ℝ}

def hit (x : ℝ) : ℝ := if x = 0 then 0 else 1

omit [NeZero L] in
theorem hit_pos (x : ℝ) : 0 ≤ hit x := by unfold hit;split <;> norm_num

omit [NeZero L] in
theorem hit_mono {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : hit x ≤ hit y := by
  by_cases h : x = 0
  · simpa [h,hit] using hit_pos y
  simp [hit,h,((lt_of_le_of_ne hx (Ne.symm h)).trans_le hy).ne']

omit [NeZero L] in
theorem hit_pair (x y u v : ℝ) :
    hit ((x*y+u*v)/2) ≤ hit x*hit y + hit u*hit v := by
  by_cases h : (x*y+u*v)/2 = 0
  · rw [h,show hit 0 = 0 from ite_eq_left rfl]
    exact add_nonneg (mul_nonneg (hit_pos _) (hit_pos _)) (mul_nonneg (hit_pos _) (hit_pos _))
  rw [hit,ite_eq_right h]
  by_cases hh : x*y = 0
  · have he : u*v ≠ 0 := fun he => h (by simp [hh,he])
    obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp he
    exact le_add_of_nonneg_of_le (mul_nonneg (hit_pos _) (hit_pos _)) (by simp [hit,hu,hv])
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hh
  exact le_add_of_le_of_nonneg (by simp [hit,hx,hy]) (mul_nonneg (hit_pos _) (hit_pos _))

omit [NeZero L] in
theorem pay_hit {x y : ℝ} (h : |x-y| ≤ t) : |x-y| ≤ (hit x+hit y)*t := by
  have ht := (abs_nonneg _).trans h
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · simp [hit,hx,hy]
    · simpa [hit,hx,hy] using h
  have he : 1 ≤ hit x + hit y := by
    exact le_add_of_le_of_nonneg (by simp [hit,hx]) (hit_pos _)
  exact h.trans (le_mul_of_one_le_left ht he)

omit [NeZero L] in
theorem count_err (F G : I → J → ℝ) {A B : ℝ}
    (hf : ∑ i, ∑ j, hit (F i j) ≤ A) (hg : ∑ i, ∑ j, hit (G i j) ≤ B)
    (ht : 0 ≤ t) (h : ∀ i j, |F i j - G i j| ≤ t) :
    (∑ i, ∑ j, |F i j - G i j|) ≤ (A+B)*t := by
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => pay_hit (h i j)).trans ?_
  simp only [←sum_mul,sum_add_distrib]
  exact mul_le_mul_of_nonneg_right (add_le_add hf hg) ht

def gridPair (L : ℕ) (σ δ d : ℝ) : VectorMask L (Knot δ d) (Knot δ d) :=
  fun i j => pair σ d (abscissa i) (abscissa j)
def interpolation (L : ℕ) [NeZero L] (σ δ d : ℝ) : VectorMask L (Knot δ d) (Knot δ d) :=
  fun i j k q => Chords.extend (lip d) (gridPair L σ δ d i j) (k+q)

omit [NeZero L] in
theorem count_grid (σ δ : ℝ) (hd : 0 < d) (k : Site L) :
    ∑ i : Knot δ d, hit (grid σ i k) ≤ 5 := by
  have he := Nat.cast_le (α:=ℝ) |>.mpr (grid_support σ δ hd k)
  rw [←sum_boole] at he
  simpa only [hit,ite_not,Nat.cast_ofNat] using he

omit [NeZero L] in
theorem count_gridPair (σ δ : ℝ) (hd : 0 < d) (k q : Site L) :
    ∑ i, ∑ j, hit (gridPair L σ δ d i j k q) ≤ 50 := by
  have hh (p r : Site L) :
      ∑ i : Knot δ d, ∑ j : Knot δ d, hit (grid σ i p) * hit (grid σ j r) ≤ 25 := by
    simp only [←mul_sum,←sum_mul]
    exact (mul_le_mul (count_grid σ δ hd p) (count_grid σ δ hd r)
      (sum_nonneg fun _ _ => hit_pos _) (by norm_num)).trans_eq (by norm_num)
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hit_pair
    (grid σ i k) (grid σ j q) (grid σ i q) (grid σ j k)).trans ?_
  simp only [sum_add_distrib]
  linarith only [hh k q,hh q k]

theorem count_interpolation (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d)
    (hd' : d ≤ δ) (hσ : σ^2 = 1) (k q : Site L) :
    ∑ i, ∑ j, hit (interpolation L σ δ d i j k q) ≤ 50 := by
  refine le_trans ?_ (count_gridPair σ δ hd (best (k+q)).1 (best (k+q)).2)
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h := (pair_compatible hδ hδ' hd hd' hσ (centers i) (centers j)).support
    (lip_pos hd).le (k+q)
  exact hit_mono h.1 h.2

theorem interp_error (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d)
    (hd' : d ≤ δ) (hσ : σ^2 = 1) (k q : Site L) :
    (∑ i, ∑ j, |(gridPair L σ δ d - interpolation L σ δ d) i j k q|) ≤
      200*lip d*radius k q := by
  have hh := lip_pos hd
  refine (count_err (fun i j => gridPair L σ δ d i j k q)
    (fun i j => interpolation L σ δ d i j k q) (count_gridPair σ δ hd k q)
    (count_interpolation hδ hδ' hd hd' hσ k q)
    (show 0 ≤ 2*lip d*radius k q by have := radius_nonneg k q; positivity)
    (fun i j => ?_)).trans_eq (by ring)
  exact (pair_compatible hδ hδ' hd hd' hσ (centers i) (centers j)).error hh.le k q

theorem interp_motion (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d)
    (hd' : d ≤ δ) (hσ : σ^2 = 1) (k q : Site L) {z : Site L} (hz : Tiny t z) :
    (∑ i, ∑ j, |interpolation L σ δ d i j k q - interpolation L σ δ d i j (k+z) q|) ≤
      800*lip d*t := by
  have hh := lip_pos hd
  have ht : 0 ≤ t := (abs_nonneg _).trans hz.1
  refine (count_err (fun i j => interpolation L σ δ d i j k q)
    (fun i j => interpolation L σ δ d i j (k+z) q)
    (count_interpolation hδ hδ' hd hd' hσ k q)
    (count_interpolation hδ hδ' hd hd' hσ (k+z) q)
    (show 0 ≤ 2*lip d*(4*t) by positivity)
    (fun i j => ?_)).trans_eq (by ring)
  unfold interpolation
  rw [add_right_comm k z q]
  refine (extend_lip hh.le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [gap_comm]
  exact gap_tiny _ hz

theorem grid_motion (hδ : 0 < δ) (hd : 0 < d) (hd' : d ≤ δ) (hσ : σ^2 = 1)
    (k : Site L) {z : Site L} (hz : Tiny t z) :
    (∑ i : Knot δ d, |grid σ i k - grid σ i (k+z)|) ≤ 40*t/d := by
  have ht : 0 ≤ t := (abs_nonneg _).trans hz.1
  rcases lt_or_ge t δ with h|h
  · refine (sum_le_sum fun i _ => pay_hit
      (show |grid σ i k - grid σ i (k+z)| ≤ 4*t/d from
        gate_step k hδ hd hσ (centers i) hz h)).trans ?_
    rw [←sum_mul,sum_add_distrib]
    exact (mul_le_mul_of_nonneg_right (add_le_add (count_grid σ δ hd k)
      (count_grid σ δ hd (k+z))) (by positivity)).trans_eq (by ring)
  · refine (sum_le_sum fun i _ => abs_sub (grid σ i k) (grid σ i (k+z))).trans ?_
    rw [sum_add_distrib]
    exact (add_le_add ((grid_overlap σ δ hd).2 k) ((grid_overlap σ δ hd).2 (k+z))).trans
      ((le_div_iff₀ hd).mpr (by linarith))

end Spectral
end Moat
