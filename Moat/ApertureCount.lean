module

public import Moat.Aperture

/-! # The shell area visible from a short incoming arc at fixed total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Aperture
open Moat.Chords Moat.Side Moat.Across Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q z : Site L} {Z Y : Finset (Site L)} {d t r u v : ℝ}


def window (z : Site L) (r t : ℝ) :=
  (shell L t).filter fun q => gap q z ≤ r

omit [NeZero L] in
theorem short_sine {x : ZMod L} (hx : 49/100 ≤ c x) : |s x| ≤ 19/20 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  linarith only [cs x,pow_le_pow_left₀ (by norm_num) hx 2]

theorem window_count (z : Site L) (ht : 0 < t) (ht' : t ≤ 1/100) (htd : t ≤ r)
    (hL : 1 ≤ t*L) : ((window z r t).card : ℝ) ≤ 48*r*t*volume L := by
  have hs : window z r t ⊆ cell L (s z.2) r t ∪
      (cell L (s z.1) r t).map (turn L).toEmbedding := by
    intro q hq
    obtain ⟨hh,hg⟩ := mem_filter.mp hq
    have he := (abs_le.mp (Thin.equation (mem_shell.mp hh))).1
    unfold gap stepDist at hg
    by_cases hy : 49/100 ≤ c q.2
    · exact mem_union_left _ <| mem_filter.mpr ⟨hh,short_sine hy,by
        linarith only [hg,abs_nonneg (c q.1 - c z.1),abs_nonneg (s q.1-s z.1),
          abs_nonneg (c q.2 - c z.2)]⟩
    have hu : turn L q ∈ shell L t := by
      rw [mem_shell,turn_g]
      exact mem_shell.mp hh
    have hx : 49/100 ≤ c q.1 := by linarith
    exact mem_union_right _ <| mem_map.mpr ⟨turn L q,mem_filter.mpr ⟨hu,short_sine hx,by
      change |s q.1 - s z.1| ≤ _
      linarith only [hg,abs_nonneg (c q.1 - c z.1),abs_nonneg (s q.2-s z.2),
        abs_nonneg (c q.2 - c z.2)]⟩,rfl⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le ..))).trans ?_
  rw [Nat.cast_add,card_map]
  linarith only [cell_card (s z.1) ht ht' hL htd,cell_card (s z.2) ht ht' hL htd]

theorem back_gap (P q l : Site L) :
    gap q (P-l) ≤ 4*gap (P-q) l := by
  have he := gap_shift (P-q) l (q-l)
  rw [show P-q+(q-l) = P-l by abel,add_sub_cancel,gap_comm] at he
  linarith only [he,gap_nonneg (P-q) l]

theorem phase_bound {p g : Site L → ℝ} (hp : Reproduces d l p)
    (hg : UnitMask g) (he : ∀ q, g q ≠ 0 → q ∈ shell L t)
    (ht : 0 < t) (ht' : t ≤ 1/100) (htd : t ≤ d) (hL : 1 ≤ t*L) (P : Site L) :
    phaseVolume (fun _ : Unit => p) (fun (_ _ : Unit) => g) P ≤
      1728*d*t*volume L := by
  simp only [phaseVolume,Fintype.sum_unique]
  rw [←sum_subset (subset_univ (window (P-l) (36*d) t)) (by
    intro q _ hh
    by_cases hq : g q = 0
    · simp [hq]
    have hz : p (P-q) = 0 := by
      by_contra hn
      apply hh
      exact mem_filter.mpr ⟨he q hq,by
        linarith only [back_gap P q l,hp.2.2.1 _ hn]⟩
    rw [hz,zero_mul])]
  refine (sum_le_sum (fun q _ => (mul_le_of_le_one_left (sq_nonneg (g q)) (hp.1 (P-q)).2).trans
    ((pow_le_pow_left₀ (hg q).1 (hg q).2 2).trans_eq (one_pow _)))).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact (window_count (P-l) ht ht' (by linarith : t ≤ 36*d) hL).trans_eq (by ring)

open Moat.Record
variable {N : ℕ} {ψ : Wave (Site L)} {T : Tag L} {f g : Site L → ℝ}

theorem restricted_test (hu : ‖ψ‖ = 1) (hs : Solo T)
    (hf : ∀ k, f k ≠ 0 → gap k l ≤ d) (hg : UnitMask g)
    (he : ∀ q, g q ≠ 0 → q ∈ shell L t)
    (ht : 0 < t) (ht' : t ≤ 1/100) (htd : t ≤ d)
    (hd : d ≤ 1/8) (hL : 1 ≤ t*L) (hl : 4 ≤ d*L) :
    (P ψ T f g)^2 ≤ (3456*d*t*volume L+1024*Spectral.mass ψ g)*Spectral.mass ψ f := by
  have hd' := ht.trans_le htd
  obtain ⟨p,hp⟩ := weight_exists hd' hd hl l
  have hv := volume_pos L
  have hh := projected (f:=fun _ : Unit => f) (p:=fun _ : Unit => p)
    (g:=fun (_ _ : Unit) => g) hs hu (fun _ k => (hp.1 k).1)
    (fun _ k hk => hp.2.1 k (hf k hk)) (fun _ => hp.2.2.2)
    (by positivity : 0 ≤ 1728*d*t*volume L) (phase_bound hp hg he ht ht' htd hL)
  simpa only [line,Fintype.sum_unique,P,
    show 2*(1728*d*t*volume L) = 3456*d*t*volume L by ring] using hh

end Aperture
end Moat
