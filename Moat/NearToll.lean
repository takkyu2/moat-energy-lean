module

public import Moat.OppositeTest
public import Moat.ApertureSum

/-! # Radial truncation of the single-axis measurement at both scales
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l P Q : Site L} {d r t h u v x y z : ℝ}


open Moat.Spectral Moat.Dual Moat.Cloud Moat.Record
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion}
    {Z Y : Finset (Site L)} {T U : Tag L}
    {a b : ℝ} {f m : Site L → ℝ}


theorem high_cut (hψ : State .hard N ψ) (hs : Solo T)
    (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hr : 0 < r) (hrt : r ≤ t) (htd : t ≤ d) (hl : 1 ≤ r*L)
    (hru : r ≤ u) (hut : u ≤ t) (htr : t ≤ 4*r) :
    |Record.P ψ T (innerCut L d t-innerCut L d r) (innerCut L d u)| ≤
      1000*toll ψ N d r := by
  have hv := volume_pos L
  refine (P_bound hψ.unit hs _ _).trans ?_
  refine le_trans ?_ (pay_toll (N:=N) (inner_loss ψ d hr hrt) hd hr)
  refine le_trans ?_ (le_mul_of_one_le_left (sqrt_nonneg _) (by norm_num : (1:ℝ) ≤ 2))
  apply sqrt_le_sqrt
  rw [mul_comm (Spectral.mass ψ _)]
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg ..)
  linarith only [(inner_unit L d u).mass_le hψ,inner_area hd hd' (hr.trans_le hru)
    (hut.trans htd) (hl.trans (mul_le_mul_of_nonneg_right hru (Nat.cast_nonneg L))),
    Nat.cast_nonneg (α:=ℝ) N,show 0 < d*r*volume L by positivity,
    mul_le_mul_of_nonneg_right (hut.trans htr) (mul_pos hd hv).le]

def measurement (ψ : Wave (Site L)) (T : Tag L) (d r : ℝ) :=
  Record.P ψ T (innerCut L d r) (innerCut L d r)

theorem step (hψ : State .hard N ψ) (hs : Solo T) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hr : 0 < r) (hrt : r ≤ t) (htr : t ≤ 4*r) (htd : t ≤ d) (hl : 1 ≤ r*L) :
    |measurement ψ T d t - measurement ψ T d r| ≤ 2000*toll ψ N d r := by
  have hi := high_cut hψ hs hd hd' hr hrt htd hl hrt le_rfl htr
  have ho := high_cut hψ hs hd hd' hr hrt htd hl le_rfl hrt htr
  rw [P_sub] at hi ho
  rw [P_swap ψ T (innerCut L d t) (innerCut L d r)] at ho
  refine (abs_sub_le _ (Record.P ψ T (innerCut L d r) (innerCut L d t)) _).trans ?_
  exact (add_le_add hi ho).trans_eq (by ring)

theorem radial (hψ : State .hard N ψ) (hs : Solo T) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hr : 0 < r) (hrt : r ≤ t) (htd : t ≤ d) (hl : 1 ≤ r*L) :
    |measurement ψ T d t - measurement ψ T d r| ≤ 4000*toll ψ N d r := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (t/r) (by norm_num : (1:ℝ) < 4)
  rw [div_lt_iff₀ hr] at hj
  induction j generalizing r with
  | zero =>
    rw [pow_zero,one_mul] at hj
    exact False.elim (not_lt_of_ge hrt hj)
  | succ j ih =>
    rcases le_total t (4*r) with ht|ht
    · exact (step hψ hs hd hd' hr hrt ht htd hl).trans (by linarith only [toll_pos ψ N d hr])
    rw [pow_succ,mul_assoc] at hj
    have he := ih (by positivity : 0 < 4*r) ht (by linarith) hj
    have hh := step hψ hs hd hd' hr (by linarith : r ≤ 4*r) le_rfl (ht.trans htd) hl
    refine (abs_sub_le _ (measurement ψ T d (4*r)) _).trans ?_
    linarith only [he,hh,toll_step ψ N d hr]

theorem radius_cost (hψ : State .hard N ψ) (hs : Solo T) (hd : 0 < d)
    (hd' : d ≤ 1/1000) (hr : 0 < r) (hrd : r ≤ d) (hl : 1 ≤ r*L)
    (hn : (N:ℝ) ≤ d*volume L) :
    |Record.P ψ T (near d) (near d) - measurement ψ T d r| ≤
      36*cost ψ d + 4000*toll ψ N d r := by
  have hx := single_bound (L:=L) (f:=near d) (fun k => shade_abs d (s k.2)) univ
  let K := paired ψ T (rank (near d) (near d))
  have he : Priced K ψ N univ 1 := by
    have ha := tensor_price hψ hs hx hx zero_le_one zero_le_one
    simpa only [K,show bundle ψ (fun x (_ _ : Unit) => T x)
      (tensor (single (near d)) (single (near d))) = K from by
      funext k l; simp [bundle,K,single,tensor,paired],one_mul] using ha
  have hk : Spectral.Symmetric K := paired_sym (fun k l => mul_comm ..) _ _
  have hm := he.telescope hk zero_le_one hd
    (hl.trans (mul_le_mul_of_nonneg_right hrd (Nat.cast_nonneg L))) hn
    (by linarith : d ≤ 3) (subset_univ _)
  have hy : level K d = measurement ψ T d d := rect_bill ..
  rw [hy,level,shell_full L le_rfl,mul_one] at hm
  exact (abs_sub_le _ (measurement ψ T d d) _).trans
    (add_le_add hm (radial hψ hs hd hd' hr hrd le_rfl hl))

def residualCost (ψ : Wave (Site L)) (N j : ℕ) (d h r : ℝ) :=
  16000000 * (annulusCost ψ N j d h / √r) +
  8000000 * (36*cost ψ d + 4000*toll ψ N d h)

theorem smooth_cost (hψ : State .hard N ψ) (hm : Solo T) (hz : Admissible r Z)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (hh : 0 < h) (hhd : h ≤ d) (hl : 1 ≤ h*L)
    (hn : (N:ℝ) ≤ d*volume L) :
    |Record.P ψ (Screen.smooth Z r T) (near d) (near d) -
      measurement ψ (Screen.smooth Z r T) d h| ≤
        4000000 * (36*cost ψ d + 4000*toll ψ N d h) := by
  have hs := (Screen.smooth_limit hz hm).solo (by norm_num)
  rw [measurement,Screen.P_divided (by norm_num : (0:ℝ)<4000000),
    Screen.P_divided (by norm_num : (0:ℝ)<4000000) ψ (Screen.smooth Z r T) (innerCut L d h),
    ←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4000000)]
  exact mul_le_mul_of_nonneg_left (radius_cost hψ hs hd hd' hh hhd hl hn) (by norm_num)

theorem enlarge (hψ : State .hard N ψ) (hm : Solo T) (hd : radii d r)
    (hh : 0 < h) (hL : 1 ≤ h*L) (hR : 1 ≤ r*L) (hn : (N:ℝ) ≤ d*volume L)
    (hhd : d^4 ≤ h) (hhr : h ≤ d*r) (j : ℕ) (hj : 3 ≤ 4^j*h) (hz : Admissible r Z) :
    ∃ R : ℝ, ∃ Y : Finset (Site L), 16*d ≤ R ∧ R ≤ 100*d ∧ Admissible R Y ∧
      |measurement ψ (Screen.smooth Y R T) d h -
        measurement ψ (Screen.smooth Z r T) d h| ≤ residualCost ψ N j d h r := by
  obtain ⟨R,Y,hr,hr',hy,he⟩ := sweep hψ hm hd hh hL hR hhd hhr j hj hz
  have hd' : d ≤ 1/1000 := by linarith [hd.2.1]
  have h₀ : h ≤ d := hhr.trans (mul_le_of_le_one_right hd.1.le (by linarith [hd.small]))
  have ha := smooth_cost hψ hm hz hd.1 hd' hh h₀ hL hn
  have hb := smooth_cost hψ hm hy hd.1 hd' hh h₀ hL hn
  refine ⟨R,Y,hr,hr',hy,?_⟩
  rw [abs_le,residualCost]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb,abs_le.mp he]

end Opposite
end Moat
