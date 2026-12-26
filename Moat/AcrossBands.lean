module

public import Moat.AcrossTrunc

/-! # Two different radial widths for the transverse corners
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Across
open Moat.Chords Moat.Side
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {d t r u v : ℝ}


open Moat.Dual Moat.Spectral Moat.Record
variable {N : ℕ} {ψ : Wave (Site L)} {T : Tag L} {a b h q : ℝ}
    {f g : Site L → ℝ}


def UnitMask (f : Site L → ℝ) := ∀ k, 0 ≤ f k ∧ f k ≤ 1

omit [NeZero L] in
theorem UnitMask.cut {S : Finset (Site L)} (hf : UnitMask f) :
    UnitMask (Spectral.cut S f) := by
  intro k
  rw [Spectral.cut]
  split
  · exact hf k
  exact ⟨le_rfl,zero_le_one⟩

theorem UnitMask.area_bound (hf : UnitMask f) {S : Finset (Site L)}
    (hs : ∀ k, k ∉ S → f k = 0) : area f ≤ S.card := by
  unfold area
  rw [←sum_subset (subset_univ S) (by
    intro k _ hk
    rw [hs k hk];norm_num)]
  simpa only [sum_const,nsmul_eq_mul,mul_one,one_pow] using sum_le_sum (s:=S)
    (fun k _ => pow_le_pow_left₀ (hf k).1 (hf k).2 2)

theorem UnitMask.mass_le (hf : UnitMask f) (hψ : State .hard N ψ) :
    Spectral.mass ψ f ≤ N := by
  rw [←mode_mass hψ]
  exact sum_le_sum fun k _ => mul_le_of_le_one_left (sq_nonneg _)
    ((pow_le_pow_left₀ (hf k).1 (hf k).2 2).trans_eq (one_pow _))

theorem inner_unit (L : ℕ) [NeZero L] (d t : ℝ) : UnitMask (innerCut L d t) :=
  UnitMask.cut (fun k => near_range d k)

theorem outer_unit (L : ℕ) [NeZero L] (d t : ℝ) : UnitMask (outerCut L d t) :=
  UnitMask.cut (fun k => far_range d k)

theorem inner_area (hd : 0 < d) (hd' : d ≤ 1/1000)
    (ht : 0 < t) (htd : t ≤ d) (hL : 1 ≤ t*L) :
    area (innerCut L d t) ≤ 48*d*t*volume L := by
  refine ((inner_unit L d t).area_bound (S:=cell L 0 (2*d) t) ?_).trans
    ((cell_card _ ht (by linarith) hL (by linarith)).trans_eq (by ring))
  intro k hk
  rw [innerCut,cut]
  split
  · rename_i h
    apply shade_off hd
    by_contra! hn
    apply hk
    exact mem_filter.mpr ⟨h,by linarith,by rw [sub_zero];linarith⟩
  rfl

theorem outer_area (d : ℝ) (ht : 0 < t) (hL : 1 ≤ t*L) :
    area (outerCut L d t) ≤ 8*t*volume L := by
  refine ((outer_unit L d t).area_bound ?_).trans (shell_card ht.le hL)
  intro k hk
  simp [outerCut,cut,hk]

theorem outer_loss (ψ : Wave (Site L)) (d h : ℝ) (hr : 0 < r) (hrh : r ≤ h) :
    Spectral.mass ψ (outerCut L d h - outerCut L d r) ≤ kinetic ψ / r^2 := by
  refine le_trans ?_ (occ_tail ψ hr (S:=univ \ shell L r) (fun _ h => (mem_sdiff.mp h).2))
  have hz (k : Site L) (hk : k ∈ shell L r) : (outerCut L d h - outerCut L d r) k = 0 := by
    simp [outerCut,cut,hk,shell_mono L hrh hk]
  unfold Spectral.mass Spectral.occ
  rw [←sum_subset (subset_univ (univ \ shell L r)) (by
    intro k hk he
    have hh : k ∈ shell L r := by_contra fun hn => he (mem_sdiff.mpr ⟨hk,hn⟩)
    rw [hz k hh];norm_num)]
  refine sum_le_sum fun k hk => mul_le_of_le_one_left (sq_nonneg _) ?_
  have he : outerCut L d r k = 0 := by simp [outerCut,cut,(mem_sdiff.mp hk).2]
  rw [Pi.sub_apply,he,sub_zero]
  exact (pow_le_pow_left₀ ((outer_unit L d h) k).1 ((outer_unit L d h) k).2 2).trans_eq (one_pow _)

theorem two_widths (hψ : State .hard N ψ) (hs : Solo T)
    (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hq : 0 < q) (hL : 1 ≤ q*L) (hn : (N:ℝ) ≤ q*volume L) (hq' : 100000000*q ≤ d^2)
    (hqr : q ≤ r) (hrh : r ≤ h) (hhd : h ≤ d)
    (j : ℕ) (hj : 3 ≤ 4^j*q) (hj' : 4^j*q ≤ 12) :
    |P ψ T (innerCut L d h) (outerCut L d r)| ≤
      faceCost ψ N j d q + 36*cost ψ h +
      √(kinetic ψ / r^2 * (96*d*h*volume L+N)) := by
  have hr := hq.trans_le hqr
  have he := trunc_price hψ hs hd hd' hq hL hn hq' (hqr.trans hrh) (by linarith) j hj hj'
  have hv := volume_pos L
  have hh := hr.trans_le hrh
  have hl := hL.trans (mul_le_mul_of_nonneg_right (hqr.trans hrh) (Nat.cast_nonneg _))
  have hm := inner_area hd hd' hh hhd hl
  have hc := P_bound hψ.unit hs (outerCut L d h - outerCut L d r) (innerCut L d h)
  have hp : 2*area (innerCut L d h) + Spectral.mass ψ (innerCut L d h) ≤
      96*d*h*volume L + N :=
    by linarith only [hm,(inner_unit L d h).mass_le hψ]
  have hb := hc.trans (sqrt_le_sqrt (mul_le_mul (outer_loss ψ d h hr hrh) hp
    (add_nonneg (mul_nonneg (by norm_num) (area_nonneg _)) (Spectral.mass_nonneg ..))
    (div_nonneg (kinetic_nonneg ψ) (sq_nonneg _))))
  rw [P_sub,P_swap ψ T (outerCut L d h),P_swap ψ T (outerCut L d r),abs_sub_comm] at hb
  linarith only [hb,he,abs_sub_abs_le_abs_sub (P ψ T (innerCut L d h) (outerCut L d r))
    (P ψ T (innerCut L d h) (outerCut L d h))]

end Across
end Moat
