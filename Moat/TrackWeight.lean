module

public import Moat.TrackSites

/-! # Summing a radial weight in a finite angular window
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

theorem ball_shell (ht : 0 < t) (hl : 1 ≤ t*L) (hu : 0 < u) (hL : 1 ≤ u*L)
    (c : Site L) : ((window c u t).card:ℝ) ≤ 800*u*t*volume L := by
  rcases le_total t u with hh|hh
  · exact window_size ht hl hh c
  have he : window c u t ⊆ ball c u := fun _ h =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  refine (Nat.cast_le.mpr (card_le_card he)).trans ((ball_count c hu hL).trans ?_)
  have hv := volume_pos L
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ u*volume L by positivity),
    show 0 ≤ u*t*volume L by positivity]

def weight (d : ℝ) (k : Site L) := (d/(d+height k))^2

omit [NeZero L] in
theorem weight_pos (d : ℝ) (k : Site L) : 0 ≤ Track.weight d k := sq_nonneg _

omit [NeZero L] in
theorem weight_le (hd : 0 < d) (k : Site L) : Track.weight d k ≤ 1 := by
  have := height_nonneg k
  exact (pow_le_pow_left₀ (by positivity) ((div_le_one (by positivity)).mpr
    (le_add_of_nonneg_right this)) 2).trans_eq (one_pow _)

theorem layer_sum (hd : 0 < d) (hu : 0 < u) (hl : 1 ≤ d*L) (hL : 1 ≤ u*L)
    (c : Site L) (j : ℕ) :
    ∑ q ∈ window c u (2^j*d), Track.weight d q ≤
      4000*u*d*volume L - 3200*u*d^2*volume L/(2^j*d) := by
  have hv := volume_pos L
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    refine (sum_le_sum fun q _ => weight_le hd q).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact (ball_shell hd hl hu hL c).trans_eq (by field_simp;ring)
  | succ j ih =>
    let v := (2:ℝ)^j*d
    have he : d ≤ v := le_mul_of_one_le_left hd.le (one_le_pow₀ (by norm_num))
    have hp := hd.trans_le he
    rw [pow_succ',mul_assoc]
    have hs : window c u v ⊆ window c u (2*v) :=
      fun _ h => mem_filter.mpr ⟨shell_mono L (by linarith) (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    rw [←sum_sdiff hs]
    have hb (k : Site L) (hk : k ∈ window c u (2*v) \ window c u v) :
        Track.weight d k ≤ (d/v)^2 := by
      have ha := mem_sdiff.mp hk
      have hm : v ≤ height k := le_of_not_ge fun h => ha.2
        (mem_filter.mpr ⟨mem_shell.mpr h,(mem_filter.mp ha.1).2⟩)
      have := height_nonneg k
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hd.le hp (by linarith)) 2
    refine (add_le_add (sum_le_sum hb) ih).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hc := ((Nat.cast_le (α:=ℝ)).mpr
      (card_le_card (sdiff_subset (s:=window c u (2*v)) (t:=window c u v)))).trans
      (ball_shell (by positivity) (by linarith only [hl,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg L)]) hu hL c)
    refine (add_le_add (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) le_rfl).trans_eq ?_
    unfold v
    field_simp
    ring

theorem weight_sum (hd : 0 < d) (hu : 0 < u) (hl : 1 ≤ d*L) (hL : 1 ≤ u*L)
    (c : Site L) :
    ∑ q ∈ ball c u, Track.weight d q ≤ 4000*u*d*volume L := by
  have hv := volume_pos L
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (3/d) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ hd] at hj
  have he : ball c u = window c u (2^j*d) := by rw [window,shell_full L hj.le];rfl
  rw [he]
  exact (layer_sum hd hu hl hL c j).trans (sub_le_self _ (by positivity))

end Track
end Moat
