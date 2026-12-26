module

public import Moat.TrackBound

/-! # Counting the overlapping cells that can see one total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Track
open Moat.Chords Moat.Localized Moat.Spectral Moat.Dual
variable {L H : ℕ} [NeZero L] {I : Type} [Fintype I]
    {c p k q z : Site L} {Z S R : Finset (Site L)}
    {T : Family L Unit I} {ψ : Wave (Site L)}
    {a b d r t s u v w A D : ℝ}


variable {C : Site L → Finset (Site L)} {W : Site L → Site L → I → ℝ}
    {e : Site L → ℝ} {B : ℝ}


open Moat.Aperture

def Grid (L H : ℕ) (u : ℝ) :=
  0 < H ∧ H ≤ L ∧ (H:ℝ) ≤ 2*u*L ∧ min 1 u*L ≤ 8*H

theorem grid (hu : 0 < u) (hL : 1 ≤ u*L) : ∃ H, Grid L H u := by
  let m := min 1 u
  let n := ⌊m*L/8⌋₊
  have hm : 0 < m := lt_min zero_lt_one hu
  have ha : (n:ℝ) ≤ m*L/8 := Nat.floor_le (by positivity)
  have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  have hb : m*L ≤ L := mul_le_of_le_one_left hl.le (min_le_left _ _)
  have hh : (n:ℝ) < L := by linarith
  refine ⟨n+1,Nat.succ_pos _,Nat.succ_le_of_lt (by exact_mod_cast hh),?_,?_⟩
  · push_cast
    linarith only [hL,ha,mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) u) hl.le]
  push_cast
  change m*L ≤ 8*((n:ℝ)+1)
  linarith only [Nat.lt_floor_add_one (m*L/8)]

omit [NeZero L] in
theorem Grid.pos (hh : Grid L H u) : 0 < H := hh.1

omit [NeZero L] in
theorem Grid.small (hh : Grid L H u) : H ≤ L := hh.2.1

theorem Grid.off (hh : Grid L H u) (h : Offset H c q) : gap q c ≤ 64*u := by
  have he (x : ZMod L) (hx : x.val < H) : |angle x| ≤ 16*u := by
    have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
    rw [abs_of_nonneg (angle_bounds _).1,angle,←mul_div_assoc,div_le_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_right pi_le_four (Nat.cast_nonneg (α:=ℝ) x.val),
      (Nat.cast_le (α:=ℝ)).mpr hx.le,hh.2.2.1]
  have hm := gap_tiny (z:=q-c) c (t:=16*u) ⟨he _ h.1,he _ h.2⟩
  rw [add_sub_cancel] at hm
  linarith only [hm]

theorem window_size (ht : 0 < t) (hl : 1 ≤ t*L) (htu : t ≤ u)
    (c : Site L) : ((window c u t).card:ℝ) ≤ 800*u*t*volume L := by
  have hv := volume_pos L
  rcases le_total t (1/100) with he|he
  · exact (window_count c ht he htu hl).trans (by
      have := ht.trans_le htu
      linarith only [show 0 < u*t*volume L by positivity])
  refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
    ((shell_card ht.le hl).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (he.trans htu) (show 0 ≤ t*volume L by positivity)]

theorem Grid.area (hh : Grid L H u) (ht : 0 < t) (hl : 1 ≤ t*L)
    (htu : t ≤ u) (hr : R ⊆ shell L t) (c : Site L) :
    ((box H c R).card:ℝ) ≤ 51200*u*t*volume L := by
  have he : box H c R ⊆ window c (64*u) t := fun _ h =>
    mem_filter.mpr ⟨hr (mem_filter.mp h).1,hh.off (mem_filter.mp h).2⟩
  exact (Nat.cast_le.mpr (card_le_card he)).trans
    ((window_size ht hl (by linarith : t ≤ 64*u) c).trans_eq (by ring))

def ball (c : Site L) (u : ℝ) := univ.filter fun q => gap q c ≤ u

theorem ball_count (c : Site L) (hu : 0 < u) (hl : 1 ≤ u*L) :
    ((ball c u).card:ℝ) ≤ 144*u^2*volume L := by
  have hv := volume_pos L
  by_cases hh : 2*u ≤ 1/2
  · have he : (ball c u).image (fun q => q-c) ⊆ disk L (2*u) := by
      intro x hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _,(gap_sub ..).trans
        (mul_le_mul_of_nonneg_left (mem_filter.mp hq).2 (by norm_num))⟩
    have ha := card_le_card he
    rw [card_image_of_injective _ (show Function.Injective (fun q : Site L => q-c)
      from fun _ _ h => sub_left_inj.mp h)] at ha
    exact (Nat.cast_le.mpr ha).trans ((disk_card (by positivity) hh
      (by linarith : 1 ≤ 2*u*L)).trans_eq (by ring))
  have hm := Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ (ball c u))
  rw [card_site,Nat.cast_pow,←volume] at hm
  exact hm.trans (le_mul_of_one_le_left hv.le (by nlinarith))

theorem Grid.ball (hh : Grid L H u) (hu : 0 < u) (hl : 1 ≤ u*L)
    (hb : 1 ≤ B) (c : Site L) : ((Track.ball c (B*u)).card:ℝ) ≤ 10000*B^2*H^2 := by
  have h₀ : 0 < B := by linarith
  have he := hh.2.2.2
  rcases le_total u 1 with ha|ha
  · rw [min_eq_right ha] at he
    refine (ball_count c (mul_pos h₀ hu) (by linarith only [hl,mul_le_mul_of_nonneg_right hb (show 0 ≤ u*L by positivity)] : 1 ≤ B*u*L)).trans ?_
    have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) (sq_nonneg B)
    unfold volume
    linarith only [ht,show 0 ≤ B^2*H^2 by positivity]
  rw [min_eq_left ha,one_mul] at he
  have hm := Nat.cast_le (α:=ℝ) |>.mpr (card_le_univ (Track.ball c (B*u)))
  rw [card_site,Nat.cast_pow] at hm
  linarith only [hm,pow_le_pow_left₀ (Nat.cast_nonneg _) he 2,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hb 2) (sq_nonneg (H:ℝ)),
    sq_nonneg (H:ℝ)]

end Track
end Moat
