module

public import Moat.PaneSide
public import Moat.TrackCharge

/-! # Uniform first and mixed increments for the actual translated front window
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Pane
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


def Frame (r : ℝ) (Z : Finset (Site L)) :=
  0 < r ∧ r ≤ 1/20 ∧ Admissible r Z ∧
    Jump Z (ex L) (128/(r*L)) ∧ Jump Z (ey L) (128/(r*L))

theorem frame (hr : 0 < r) (hr' : r ≤ 1/20) (hl : 1 ≤ r*L) :
    Frame r (pieces L r) :=
  ⟨hr,hr',admissible hr hr' hl,jump hr hr' (x_side ..),jump hr hr' (y_side ..)⟩

theorem Frame.admissible (h : Frame r Z) : Admissible r Z := h.2.2.1

theorem Frame.pos (h : Frame r Z) : 0 < (Z.card:ℝ) := h.admissible.2.1

def kernel (Z : Finset (Site L)) := soften Z (Cloud.base Z) 3

omit [NeZero L] in
theorem limits (Z : Finset (Site L)) (k : Site L) : |Pane.kernel Z k| ≤ 1 := by
  have he := soften_unit Z (base_unit Z) 3 k
  exact (abs_of_nonneg he.1).trans_le he.2

theorem Frame.steps (h : Frame r Z) (k : Site L) :
    |Pane.kernel Z (k+ex L)-Pane.kernel Z k| ≤ 128/(r*L) ∧
    |Pane.kernel Z (k+ey L)-Pane.kernel Z k| ≤ 128/(r*L) ∧
    |Pane.kernel Z (k+ex L+ey L)-Pane.kernel Z (k+ex L) -
      (Pane.kernel Z (k+ey L)-Pane.kernel Z k)| ≤ (128/(r*L))^2 := by
  have he (n : ℕ) (k : Site L) : |soften Z (Cloud.base Z) n k| ≤ 1 := by
    have hx := soften_unit Z (base_unit Z) n k
    exact (abs_of_nonneg hx.1).trans_le hx.2
  have := h.1
  exact ⟨(h.2.2.2.1.diff h.pos zero_le_one (he 2) k).trans_eq (mul_one _),
    (h.2.2.2.2.diff h.pos zero_le_one (he 2) k).trans_eq (mul_one _),
    Jump.twice h.pos (by positivity) h.2.2.2.1 h.2.2.2.2 (he 1) k⟩

theorem Frame.lip (h : Frame r Z) (k q : Site L) :
    |Pane.kernel Z k-Pane.kernel Z q| ≤ 512*gap k q/r := by
  have := h.1
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  exact (lipschitz (by positivity : 0 ≤ 128/(r*L))
    (fun k => (h.steps k).1) (fun k => (h.steps k).2.1) k q).trans_eq (by field_simp;ring)

theorem Frame.zone (h : Frame r Z) (n : ℕ) (z : Site L)
    (hz : soften Z (Cloud.base Z) n z ≠ 0) : gap z 0 ≤ r+2*n*r := by
    induction n generalizing z with
    | zero =>
      have hx : z ∈ Z := by_contra fun hn => hz (by simp [soften,Cloud.base,hn])
      simpa using (mem_filter.mp (h.admissible.2.2.1 hx)).2
    | succ n ih =>
      rw [soften,Cloud.avg,div_eq_mul_inv] at hz
      obtain ⟨w,hw,hn⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hz)
      push_cast
      linarith only [ih _ hn,gap_tri z (z-w) 0,gap_comm z (z-w),gap_back z w,
        (mem_filter.mp (h.admissible.2.2.1 hw)).2]

theorem Frame.live (h : Frame r Z) (he : Pane.kernel Z (k-q) ≠ 0) : gap k q ≤ 14*r := by
  have hx := gap_shift (k-q) 0 q
  rw [sub_add_cancel,zero_add] at hx
  have hg := h.zone 3 _ he
  push_cast at hg
  linarith only [hx,hg]

theorem Frame.count (h : Frame r Z) (k : Site L) :
    ((univ.filter fun q => Pane.kernel Z (k-q) ≠ 0).card:ℝ) ≤ 4000000*Z.card := by
  have hh : (univ.filter fun q => Pane.kernel Z (k-q) ≠ 0).image (fun q => k-q) ⊆ thick L r := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    have he := (mem_filter.mp hq).2
    have hd := h.zone 3 _ he
    push_cast at hd
    exact mem_filter.mpr ⟨mem_univ _,by linarith only [hd,h.1]⟩
  have he := card_le_card hh
  rw [card_image_of_injective _ (show Function.Injective (fun q => k-q) from (Equiv.subLeft k).injective)] at he
  have hc := h.admissible.2.2.2
  rw [frac,frac,←mul_div_assoc,div_le_div_iff_of_pos_right (volume_pos L)] at hc
  exact (Nat.cast_le.mpr he).trans hc

end Pane
end Moat
