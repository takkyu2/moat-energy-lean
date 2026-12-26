module

public import Moat.OppositeCharge

/-! # Subtracting the slanted average on the first leg
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l P Q : Site L} {d r t h u v x y z : ℝ}


open Moat.Localized Moat.Spectral Moat.Dual
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion}
    {S T Z Y : Finset (Site L)} {M : Family L Unit Unit}
    {a b A : ℝ} {w z : Site L}


theorem first_step (hd : radii d r) (ha : 0 < a) (hz : Slant d a Z) (k : Site L) :
    |near d k - Spectral.avg Z (near d) k| ≤ gain d r a := by
  have hx := hd.1
  have hr := hd.2.2.1
  refine (average_error hz.pos (near d k) (fun z => near d (k+z))).trans ?_
  rw [div_le_iff₀ hz.pos]
  refine (sum_le_card_nsmul _ _ (gain d r a) ?_).trans_eq (by rw [nsmul_eq_mul,mul_comm])
  intro z hh
  refine (shade_step hx _ _).trans ?_
  have he : |s k.2-s (k+z).2| ≤ a/1000/d :=
    (abs_sub_comm ..).trans_le ((trig_step ..).2.trans (hz.2.1 z hh).2)
  refine (div_le_div_of_nonneg_right he hx.le).trans ?_
  rw [gain]
  field_simp
  linarith only [hd.2.2.2,hx]

theorem first_eq (d : ℝ) (ψ : Wave (Site L)) (M : Family L Unit Unit)
    (Z S T : Finset (Site L)) :
    rect (bundle ψ M (source L d - smear Z (source L d))) S T =
      bill (Spectral.atom ψ (fun x => M x () ()))
        (rank (cut S (near d - Spectral.avg Z (near d))) (cut T (near d))) := by
  rw [←rect_bill]
  simp only [rect,bundle,Pi.sub_apply,Fintype.sum_unique,smear_value,source,rank,←sum_mul,
    Spectral.avg,sub_mul,div_mul_eq_mul_div]

theorem gain_sq (hd : radii d r) (ha : 0 < a) (ha' : a ≤ min t (d*r)) :
    gain d r a ^ 2 ≤ 10^60*t/(d*r) := by
  have hx := hd.1
  have hr := hd.2.2.1
  have hh := mul_le_mul (le_min_iff.mp ha').1 (le_min_iff.mp ha').2 ha.le
    (ha.trans_le (le_min_iff.mp ha').1).le
  rw [gain]
  field_simp
  linarith only [hh]

theorem drift_charge (hψ : State rep N ψ) (hm : Free M)
    (hd : radii d r) (ht : 0 < t) (hL : 1 ≤ t*L)
    (ha : 0 < a) (ha' : a ≤ min t (d*r)) (hz : Slant d a Z) :
    Side.Charged (bundle ψ M (source L d - smear Z (source L d))) ψ (shell L t)
      (rangeCost L N d r t a 1) := by
  intro S T _ hs
  have hv := volume_pos L
  have hx := hd.1
  have hr := hd.2.2.1
  have h₀ : Solo (fun x => M x () ()) := hm.solo () ()
  rw [first_eq]
  have hg : 0 ≤ gain d r a := by unfold gain;positivity
  have hm' := cut_bound (T:=S) ψ (near d - Spectral.avg Z (near d))
    (fun k _ => first_step hd ha hz k) hg
  have hu : UnitMask (cut T (near d)) := UnitMask.cut fun k => near_range d k
  have hu' : area (cut T (near d)) ≤ 10^11*(d+t/r)*t*volume L := by
    refine (hu.area_bound ?_).trans (localized_count hd ht hL hs)
    intro q hq
    rw [cut]
    split
    · rename_i he
      exact shade_off hx (le_of_not_ge fun hy => hq (mem_filter.mpr ⟨he,
        hy.trans (by rw [reach];linarith only [hx,div_nonneg (by positivity : 0 ≤ 10*t) hr.le])⟩))
    rfl
  have hm₁ : Spectral.mass ψ (cut T (near d)) ≤ N := by
    refine (cut_bound ψ _ (fun k _ => shade_abs d (s k.2)) zero_le_one).trans ?_
    rw [one_pow,one_mul]
    exact occ_le hψ T
  have ho := occ_nonneg ψ S
  apply le_of_sq_le_sq _ (by unfold rangeCost;positivity)
  rw [sq_abs,mul_pow,sq_sqrt ho]
  refine (h₀.rank_le hψ.unit _ _).trans ((mul_le_mul hm' (add_le_add
    (mul_le_mul_of_nonneg_left hu' (by norm_num)) hm₁)
    (add_nonneg (mul_nonneg (by norm_num) (area_nonneg _)) (mass_nonneg ..)) (by positivity)).trans ?_)
  rw [mul_right_comm _ (occ ψ S)]
  apply mul_le_mul_of_nonneg_right _ ho
  rw [mul_add,rangeCost,mul_add (10^48:ℝ),add_sq]
  refine add_le_add (le_add_of_le_of_nonneg ?_ (by positivity)) ?_
  · refine le_trans ?_ (comm_cost hd ht ha)
    linarith only [show 0 ≤ (10^11*(d+t/r)*t*volume L)*(gain d r a)^2 by positivity]
  rw [mul_pow,one_mul,sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right (gain_sq hd ha ha') (Nat.cast_nonneg N)).trans ?_
  field_simp
  linarith only [Nat.cast_nonneg (α:=ℝ) N]

end Opposite
end Moat
