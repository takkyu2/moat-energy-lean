module

public import Moat.SidePanel
public import Moat.GridMask

/-! # A uniform sine chart with bounded overlap
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Side
open Moat.Chords Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v : ℝ}


open Moat.Spectral

def centers (d : ℝ) := (range (⌊2/d⌋₊+1)).filter fun i : ℕ => Good d (i*d-1)
abbrev CenterIndex (d : ℝ) := ↥(centers d)
def point (i : CenterIndex d) := (i.val:ℝ)*d-1

omit [NeZero L] in
theorem good (i : CenterIndex d) : Good d (point i) :=
  (mem_filter.mp i.property).2

omit [NeZero L] in
theorem cover_points (hd : 0 < d) (hd' : d ≤ 1/1000)
    {x : ℝ} (hx : 4*d ≤ |x|) (hx' : |x| ≤ 89/100) :
    ∃ i : CenterIndex d, |x - point i| ≤ d := by
  have hx₀ : 0 ≤ x+1 := by linarith [abs_le.mp hx']
  let i := ⌊(x+1)/d⌋₊
  have he : (i:ℝ)*d ≤ x+1 := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have hf : x+1 < ((i:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hh : |x-(i*d-1)| ≤ d := by rw [abs_le];constructor <;> linarith
  have hg : Good d (i*d-1) := by
    constructor
    · linarith [abs_sub_abs_le_abs_sub x (i*d-1)]
    have ha := abs_sub_abs_le_abs_sub (i*d-1) x
    rw [abs_sub_comm (i*d-1) x] at ha
    linarith
  have hk : i ∈ centers d := by
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [abs_le.mp hx']) hd.le))),hg⟩
  exact ⟨⟨i,hk⟩,hh⟩

def panels (σ : ℝ) (i : CenterIndex d) (k : Site L) := panel σ d (point i) k

omit [NeZero L] in
theorem panels_support (σ : ℝ) (hd : 0 < d) (k : Site L) :
    (univ.filter fun i : CenterIndex d => panels σ i k ≠ 0).card ≤ 5 := by
  let S := univ.filter fun i : CenterIndex d => panels σ i k ≠ 0
  have he : S.card ≤ 5 := by
    rw [←card_image_of_injective S (Subtype.val_injective)]
    apply small_diameter
    intro i hi j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    have hact (i : CenterIndex d) (hi : i ∈ S) : |s k.2 - point i| < 2*d := by
      have hh : panel σ d (point i) k ≠ 0 := (mem_filter.mp hi).2
      exact (panel_active hd hh).2
    have hx := abs_lt.mp (hact p hp)
    have hy := abs_lt.mp (hact q hq)
    unfold point at hx hy
    have hh : (p.val:ℝ) ≤ q.val + 4 := by
      apply le_of_mul_le_mul_right _ hd
      linarith only [hx,hy]
    exact_mod_cast hh
  exact he

omit [NeZero L] in
theorem panels_overlap (σ : ℝ) (hd : 0 < d) :
    Overlap (L := L) (I := CenterIndex d) (panels σ) 5 := by
  refine ⟨fun _ _ => panel_bound ..,fun k => ?_⟩
  let S := univ.filter fun i : CenterIndex d => panels σ i k ≠ 0
  have he : S.card ≤ 5 := panels_support σ hd k
  rw [←sum_subset (subset_univ S) (by
    intro i hi hh
    have hx : panels σ i k = 0 := by_contra fun hn => hh (mem_filter.mpr ⟨hi,hn⟩)
    rw [hx,abs_zero])]
  refine (sum_le_card_nsmul S _ 1 (fun i _ => panel_bound ..)).trans ?_
  rw [nsmul_eq_mul,mul_one]
  exact_mod_cast he

def viewArc (L : ℕ) [NeZero L] (σ d t : ℝ) := (shell L t).filter fun k =>
  4*d ≤ |s k.2| ∧ |s k.2| ≤ 89/100 ∧ 0 < σ*s k.1

def beams (L : ℕ) [NeZero L] (σ d t : ℝ) (i : CenterIndex d) :=
  cut (shell L t) (panels σ i)

theorem signal (ψ : Wave (Site L)) (σ t : ℝ) (hd : 0 < d) (hd' : d ≤ 1/1000) :
    occ ψ (viewArc L σ d t) ≤ 4 * ∑ i, Spectral.mass ψ (beams L σ d t i) := by
  have he (k : Site L) (hk : k ∈ viewArc L σ d t) :
      1/4 ≤ ∑ i, (beams L σ d t i k)^2 := by
    obtain ⟨hs,hx,hy,hz⟩ := mem_filter.mp hk
    obtain ⟨i,hi⟩ := cover_points hd hd' hx hy
    have ht : 1/2 ≤ beams L σ d t i k := by
      simp only [beams,cut,ite_eq_left hs,panels,panel,ite_eq_left hz]
      exact psi_core hd hi
    exact (show 1/4 ≤ (beams L σ d t i k)^2 by nlinarith).trans
      (single_le_sum (f := fun j => (beams L σ d t j k)^2)
        (fun _ _ => sq_nonneg _) (mem_univ i))
  linarith only [sum_mass_ge ψ _ he]

end Side
end Moat
