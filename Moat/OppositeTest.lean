module

public import Moat.OppositeAnnulus
public import Moat.ScreenSplit

/-! # Passing from two bounded filters to a normalized annulus test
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


theorem minus (h : Screen.Limited T a) : Screen.Limited (-T) a := by
  constructor
  · intro x z φ
    simp only [Pi.neg_apply,LinearMap.neg_apply,map_neg,h.1 _ z _]
  intro x φ
  rw [Pi.neg_apply,LinearMap.neg_apply,norm_neg]
  exact h.2 x φ

theorem difference (h : Screen.Limited T a) (h' : Screen.Limited U b) :
    Screen.Limited (T-U) (a+b) := by
  rw [sub_eq_add_neg]
  exact h.plus (minus h')

theorem pair_sub (ψ : Wave (Site L)) (T U : Tag L) (f m : Site L → ℝ) :
    Record.P ψ (T-U) f m = Record.P ψ T f m - Record.P ψ U f m := by
  simp only [P_eq,Pi.sub_apply,LinearMap.sub_apply,inner_sub_left,Complex.sub_re,
    sum_sub_distrib]

theorem atom_sub (ψ : Wave (Site L)) (T U : Tag L) (k l : Site L) :
    Spectral.atom ψ (T-U) k l = Spectral.atom ψ T k l - Spectral.atom ψ U k l := by
  simp only [Spectral.atom,Pi.sub_apply,LinearMap.sub_apply,inner_sub_left,Complex.sub_re,
    sum_sub_distrib]

theorem atom_divided (ψ : Wave (Site L)) (T : Tag L) (a : ℝ) (k l : Site L) :
    Spectral.atom ψ (Screen.divided a T) k l = a⁻¹ * Spectral.atom ψ T k l := by
  simp only [Spectral.atom,Screen.divided,LinearMap.smul_apply,inner_smul_left,
    Complex.conj_ofReal,←Complex.ofReal_inv,Complex.re_ofReal_mul,mul_sum]

theorem seen (hz : Admissible r Z) (hy : Admissible (4*r) Y) (hr : 0 < r) (ψ : Wave (Site L))
    (T : Tag L) (a : ℝ) :
    Focus ψ (fun x _ _ => Screen.divided a (Screen.smooth Y (4*r) T-Screen.smooth Z r T) x) r := by
  intro k l he
  change Spectral.atom ψ (Screen.divided a _) k l ≠ 0 at he
  rw [atom_divided,atom_sub,Screen.atom_smooth hz,Screen.atom_smooth hy,Screen.χ,Screen.χ] at he
  constructor
  · by_contra! hn
    rw [hz.values.2.1 (k+l) hn.le,hy.values.2.1 (k+l) (by linarith),sub_self,mul_zero] at he
    contradiction
  by_contra! hn
  rw [hz.values.2.2 (k+l) (by linarith),hy.values.2.2 (k+l) (by linarith),sub_self,mul_zero] at he
  contradiction

theorem smooth_step (hψ : State .hard N ψ) (hm : Solo T)
    (hd : radii d r) (hh : 0 < h) (hL : 1 ≤ h*L) (hR : 1 ≤ r*L)
    (hhd : d^4 ≤ h) (hhr : h ≤ d*r) (j : ℕ) (hj : 3 ≤ 4^j*h)
    (hz : Admissible r Z) (hy : Admissible (4*r) Y) :
    |Record.P ψ (Screen.smooth Y (4*r) T) (near d) (near d) -
      Record.P ψ (Screen.smooth Z r T) (near d) (near d)| ≤
      8000000 * (annulusCost ψ N j d h / √r) := by
  have ht := difference (Screen.smooth_limit hy hm) (Screen.smooth_limit hz hm)
  rw [show (4000000:ℝ)+4000000 = 8000000 by norm_num] at ht
  rw [←pair_sub,Screen.P_divided (by norm_num : (0:ℝ) < 8000000),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 8000000)]
  exact mul_le_mul_of_nonneg_left (annulus hψ (ht.solo (by norm_num)) (seen hz hy hd.2.2.1 _ _ _)
    hd hh hL hR hhd hhr j hj) (by norm_num)

theorem annulus_nonneg (ψ : Wave (Site L)) (N j : ℕ) (d : ℝ) (hh : 0 < h) :
    0 ≤ annulusCost ψ N j d h := by
  unfold annulusCost seriesCost
  positivity

theorem sweep (hψ : State .hard N ψ) (hm : Solo T)
    (hd : radii d r) (hh : 0 < h) (hL : 1 ≤ h*L) (hR : 1 ≤ r*L)
    (hhd : d^4 ≤ h) (hhr : h ≤ d*r) (j : ℕ) (hj : 3 ≤ 4^j*h)
    (hz : Admissible r Z) :
    ∃ R : ℝ, ∃ Y : Finset (Site L), 16*d ≤ R ∧ R ≤ 100*d ∧ Admissible R Y ∧
      |Record.P ψ (Screen.smooth Y R T) (near d) (near d) -
        Record.P ψ (Screen.smooth Z r T) (near d) (near d)| ≤
        16000000 * (annulusCost ψ N j d h / √r) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (16*d/r) (by norm_num : (1:ℝ) < 4)
  rw [div_lt_iff₀ hd.2.2.1] at hn
  induction n generalizing Z r with
  | zero =>
    rw [pow_zero,one_mul] at hn
    refine ⟨r,Z,hn.le,hd.2.2.2,hz,?_⟩
    have := annulus_nonneg ψ N j d hh
    rw [sub_self,abs_zero]
    positivity
  | succ n ih =>
    by_cases hu : 16*d ≤ r
    · refine ⟨r,Z,hu,hd.2.2.2,hz,?_⟩
      have := annulus_nonneg ψ N j d hh
      rw [sub_self,abs_zero]
      positivity
    have hr := hd.2.2.1
    have hx := hd.1
    have hd' : radii d (4*r) := ⟨hx,hd.2.1,by positivity,by linarith⟩
    have hl : 1 ≤ 4*r*L := by linarith
    have hy := admissible (by positivity : 0 < 4*r) (by linarith [hd'.small]) hl
    rw [pow_succ,mul_assoc] at hn
    obtain ⟨v,Y,hv,hv',hy',he⟩ := ih hd' hl (by linarith only [hhr,mul_pos hx hr]) hy hn
    refine ⟨v,Y,hv,hv',hy',?_⟩
    refine (abs_sub_le _ (Record.P ψ (Screen.smooth (pieces L (4*r)) (4*r) T)
      (near d) (near d)) _).trans ?_
    have ha := smooth_step hψ hm hd hh hL hR hhd hhr j hj hz hy
    rw [Side.sqrt_next hr] at he
    exact (add_le_add he ha).trans_eq (by ring)

end Opposite
end Moat
