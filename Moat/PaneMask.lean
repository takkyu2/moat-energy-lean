module

public import Moat.PaneFrame

/-! # Motion of the angular masks in a crossed pair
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


def Tame (r : ℝ) (f : Site L → ℝ) :=
  UnitMask f ∧ (∀ k, f (k+ex L) = f k) ∧
    ∀ k q, |f k-f q| ≤ 10*gap k q/r

omit [NeZero L] in
theorem Tame.bound (h : Tame r f) (k : Site L) : |f k| ≤ 1 :=
  (abs_of_nonneg (h.1 k).1).trans_le (h.1 k).2

omit [NeZero L] in
theorem sine_gap (k q : Site L) : |s k.2-s q.2| ≤ gap k q :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_left (step_nonneg ..))

omit [NeZero L] in
theorem tame_near (L : ℕ) (hr : 0 < r) (hd : r ≤ d) : Tame r (near (L:=L) d) := by
  refine ⟨near_range d,fun k => by simp [near,ex],fun k q =>
    (shade_step (hr.trans_le hd) _ _).trans ?_⟩
  exact (div_le_div_of_nonneg_right (show |s k.2-s q.2| ≤ 10*gap k q by
    linarith [sine_gap k q,abs_nonneg (s k.2-s q.2)]) (hr.trans_le hd).le).trans
    (div_le_div_of_nonneg_left (by have := gap_nonneg k q;positivity) hr hd)

omit [NeZero L] in
theorem tame_far (L : ℕ) (hr : 0 < r) (hd : r ≤ d) : Tame r (far (L:=L) d) := by
  have he := tame_near L hr (by linarith : r ≤ 8*d)
  refine ⟨far_range d,fun k => by rw [far,he.2.1];rfl,fun k q => ?_⟩
  rw [far,far,sub_sub_sub_cancel_left,abs_sub_comm]
  exact he.2.2 k q

theorem step_bound (L : ℕ) [NeZero L] (k : Site L) :
    gap (k+ey L) k ≤ 16/L := by
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have ht : |angle (1:ZMod L)| ≤ 8/L := by
    rw [abs_of_nonneg (angle_bounds _).1,angle,←mul_div_assoc]
    have hh : (((1:ZMod L).val):ℝ) ≤ 1 := by
      rw [ZMod.val_one_eq_one_mod]
      exact_mod_cast Nat.mod_le 1 L
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hh (by positivity :
      (0:ℝ) ≤ 2*π)).trans (by linarith [pi_le_four])) hp.le
  simp only [gap,ey,Prod.fst_add,Prod.snd_add,add_zero,stepDist,sub_self,abs_zero,zero_add]
  exact (add_le_add ((trig_step ..).1.trans ht) ((trig_step ..).2.trans ht)).trans_eq (by ring)

def angular (f g : Site L → ℝ) (P q : Site L) := f (P-q)*g q

omit [NeZero L] in
theorem angular_unit (hf : Tame r f) (hg : Tame r g) (P q : Site L) :
    |angular f g P q| ≤ 1 := by
  rw [angular,abs_mul]
  exact (mul_le_mul (hf.bound _) (hg.bound _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

omit [NeZero L] in
theorem x_fixed (hf : Tame r f) (hg : Tame r g) (P q : Site L) :
    angular f g P (q+ex L) = angular f g P q := by
  have h := hf.2.1 (P-(q+ex L))
  rw [show P-(q+ex L)+ex L = P-q by abel] at h
  rw [angular,angular,←h,hg.2.1]

theorem angular_change (hr : 0 < r) (hf : Tame r f) (hg : Tame r g)
    (P q k : Site L) :
    |angular f g P k - angular f g P q| ≤ 50*gap k q/r := by
  rw [angular,angular]
  refine (abs_sub_le _ (f (P-q)*g k) _).trans ?_
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
  have hh : gap (P-k) (P-q) ≤ 4*gap k q := by
    have he := back_gap P (P-k) q
    rw [sub_sub_cancel] at he
    exact he
  exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hg.bound _)).trans (hf.2.2 _ _))
    ((mul_le_of_le_one_left (abs_nonneg _) (hf.bound _)).trans (hg.2.2 _ _))).trans
    (by rw [←add_div];exact div_le_div_of_nonneg_right (by linarith only [hh]) hr.le)

theorem y_change (hr : 0 < r) (hf : Tame r f) (hg : Tame r g) (P q : Site L) :
    |angular f g P (q+ey L)-angular f g P q| ≤ 800/(r*L) := by
  refine (angular_change hr hf hg ..).trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (step_bound L q) (by norm_num)) hr.le).trans_eq ?_)
  ring

end Pane
end Moat
