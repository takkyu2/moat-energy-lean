module

public import Moat.SmoothPair
public import Moat.PatchCount

/-! # A discrete cover by oriented splines with bounded overlap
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

def knots (δ d : ℝ) : Finset ℕ :=
  (range (⌊1/d⌋₊+1)).filter fun i => Center δ d (i*d)
abbrev Knot (δ d : ℝ) := ↥(knots δ d)
def abscissa {δ d : ℝ} (i : Knot δ d) := (i.val:ℝ)*d

variable {δ d σ s : ℝ}

omit [NeZero L] in
theorem centers (i : Knot δ d) : Center δ d (abscissa i) :=
  (mem_filter.mp i.property).2

omit [NeZero L] in
theorem knot_count (δ : ℝ) (hd : 0 < d) (hd' : d ≤ 1) :
    (Fintype.card (Knot δ d):ℝ) ≤ 2/d := by
  rw [Fintype.card_coe,knots]
  refine (Nat.cast_le.mpr (card_filter_le ..)).trans ?_
  rw [card_range,Nat.cast_add,Nat.cast_one]
  exact (add_le_add (Nat.floor_le (by positivity : (0:ℝ) ≤ 1/d))
    ((one_le_div hd).mpr hd')).trans_eq (by ring)

omit [NeZero L] in
theorem find_center (hd : 0 < d) (hd' : 3*d ≤ δ) {x : ℝ} (hx : 2*δ ≤ x)
    (hx' : x ≤ 1-2*δ) : ∃ i : Knot δ d, |x-abscissa i| ≤ d := by
  have hx₀ : 0 ≤ x := by linarith
  have he : (⌊x/d⌋₊:ℝ)*d ≤ x := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have hf := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (x/d))
  have hk : ⌊x/d⌋₊ ∈ knots δ d := by
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hd.le))),
      by constructor <;> linarith⟩
  refine ⟨⟨_,hk⟩,?_⟩
  change |x - (⌊x/d⌋₊:ℝ)*d| ≤ d
  rw [abs_le];constructor <;> linarith

omit [NeZero L] in
theorem small_diameter (S : Finset ℕ) (h : ∀ i ∈ S, ∀ j ∈ S, i ≤ j+4) :
    S.card ≤ 5 := by
  rcases S.eq_empty_or_nonempty with he|he
  · simp [he]
  let i := S.min' he
  have hi : i ∈ S := min'_mem _ _
  have hs : S ⊆ Icc i (i+4) := fun j hj =>
    mem_Icc.mpr ⟨min'_le _ _ hj,h j hj i hi⟩
  exact (card_le_card hs).trans (by rw [Nat.card_Icc];omega)

def grid (σ : ℝ) (i : Knot δ d) (k : Site L) := gate σ d (abscissa i) k

omit [NeZero L] in
theorem grid_support (σ δ : ℝ) (hd : 0 < d) (k : Site L) :
    (univ.filter fun i : Knot δ d => grid σ i k ≠ 0).card ≤ 5 := by
  let S := univ.filter fun i : Knot δ d => grid σ i k ≠ 0
  have he : S.card ≤ 5 := by
    rw [←card_image_of_injective S (Subtype.val_injective)]
    apply small_diameter
    intro i hi j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    have hact (i : Knot δ d) (hi : i ∈ S) : |c k.1 - abscissa i| < 2*d := by
      have hh : gate σ d (abscissa i) k ≠ 0 := (mem_filter.mp hi).2
      exact (gate_active hd hh).2
    have hx := abs_lt.mp (hact p hp)
    have hy := abs_lt.mp (hact q hq)
    unfold abscissa at hx hy
    have hh : (p.val:ℝ) ≤ q.val + 4 := by
      apply le_of_mul_le_mul_right _ hd
      linarith only [hx,hy]
    exact_mod_cast hh
  exact he

omit [NeZero L] in
theorem grid_overlap (σ δ : ℝ) (hd : 0 < d) :
    Overlap (L := L) (I := Knot δ d) (grid σ) 5 := by
  refine ⟨fun _ _ => gate_bound ..,fun k => ?_⟩
  let S := univ.filter fun i : Knot δ d => grid σ i k ≠ 0
  have he : S.card ≤ 5 := grid_support σ δ hd k
  rw [←sum_subset (subset_univ S) (by
    intro i hi hh
    have hx : grid σ i k = 0 := by_contra fun hn => hh (mem_filter.mpr ⟨hi,hn⟩)
    rw [hx,abs_zero])]
  refine (sum_le_card_nsmul S _ 1 (fun i _ => gate_bound ..)).trans ?_
  rw [nsmul_eq_mul,mul_one]
  exact_mod_cast he

def focus (L : ℕ) [NeZero L] (σ δ d s : ℝ) (i : Knot δ d) :=
  cut (shell L s) (grid σ i)

def zone (L : ℕ) [NeZero L] (σ δ s : ℝ) := (shell L s).filter fun k =>
  2*δ ≤ c k.1 ∧ c k.1 ≤ 1-2*δ ∧ 0 < σ*Chords.s k.1

theorem grid_mass (ψ : Wave (Site L)) (σ s : ℝ) (hd : 0 < d)
    (hd' : 3*d ≤ δ) :
    occ ψ (zone L σ δ s) ≤ 4 * ∑ i, mass ψ (focus L σ δ d s i) := by
  have he (k : Site L) (hk : k ∈ zone L σ δ s) :
      1/4 ≤ ∑ i, (focus L σ δ d s i k)^2 := by
    obtain ⟨hs,hx,hy,hz⟩ := mem_filter.mp hk
    obtain ⟨i,hi⟩ := find_center hd hd' hx hy
    have ht : 1/2 ≤ focus L σ δ d s i k := by
      simp only [focus,cut,ite_eq_left hs,grid,gate,ite_eq_left hz]
      exact Window.psi_core hd hi
    exact (show 1/4 ≤ (focus L σ δ d s i k)^2 by nlinarith).trans
      (single_le_sum (f := fun j => (focus L σ δ d s j k)^2)
        (fun _ _ => sq_nonneg _) (mem_univ i))
  linarith only [sum_mass_ge ψ _ he]

theorem grid_rows (σ δ : ℝ) (hd : 0 < d) (hd' : d ≤ 1) (hs : 0 < s)
    (hs' : s ≤ 1/4) (hsd : s ≤ d) (hL : 1 ≤ s * L) (x : Site L) :
    RowBound (packets (focus L σ δ d s) x) (240*√d*s) := by
  have hp := volume_pos L
  have he (i : Knot δ d) :
      ∑ k, |focus L σ δ d s i k| ≤ 48*√d*s*volume L := by
    have hz (k : Site L) (hk : k ∉ patch L (abscissa i) d s) :
        |focus L σ δ d s i k| = 0 := by
      rw [abs_eq_zero]
      by_contra hn
      unfold focus cut grid at hn
      split at hn
      · exact hk (mem_filter.mpr ⟨by assumption,(gate_active hd hn).2.le⟩)
      · contradiction
    have hh := ((grid_overlap (L := L) σ δ hd).restrict (shell L s)).1 i
    exact (bounded_sum _ hz hh).trans (by rw [one_mul];exact patch_size _ hs hs' hsd hd' hL)
  have ho : Overlap (focus L σ δ d s) 5 := (grid_overlap σ δ hd).restrict _
  rw [show 240*√d*s = 5*(48*√d*s*volume L)/volume L by field_simp;ring]
  exact ho.row he (by norm_num) x

end Spectral
end Moat
