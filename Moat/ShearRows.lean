module

public import Moat.ShearArc

/-! # Joint row-weight and normal-term bounds for a smoothed transverse symbol
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Shear
open Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L}
    {x y a b c d t e δ u v : ℝ}

open Moat.Chords
variable {k q l p z : Site L} {r h α β η : ℝ}

variable {B H T : ℝ}

open Moat.Trio

open Ascent
variable {w C : ℝ}


variable {J : Type} [Fintype J] {W : Site L → J → ℝ} {Z : Finset (Site L)}

def Located (α η δ A : ℝ) (W : Site L → J → ℝ) :=
  ∀ P, W P ≠ 0 → ∃ o k l, Arc α η δ o P k l ∧ ∑ j, W P j ^ 2 ≤ A * π * jac o l

theorem move {o : Bool} (hδ : 0 < δ) (hη : 0 < η)
    (h : Arc α (η/4) δ o (p+z) k l) (hz : gap z 0 ≤ η/4*δ) :
    Arc α η δ o p k l := by
  obtain ⟨hk,hl,hg,hk',hc,hj⟩ := h
  have ha := mul_pos hη hδ
  have hv : gap (p+z) p ≤ 2*gap z 0 := by
    simpa only [zero_add,add_comm z p] using gap_shift z 0 p
  exact ⟨by linarith,by linarith,by
    linarith only [gap_tri p (p+z) (k+l),gap_comm p (p+z),hg,hv,hz,ha],
    by linarith,by linarith,hj⟩

variable {A : ℝ}

theorem weighted (hw : Located α (η/4) δ A W) (hδ : 0 < δ) (hη : 0 < η)
    (hα : 0 < α) (hC : 0 < C) (hA : 0 ≤ A)
    (h : ∀ o, ∀ P k l : Site L, Arc α η δ o P k l →
      pairSum δ P ≤ C*w^4 / (2*π * jac o l))
    (P v : Site L) (hz : gap v 0 ≤ η/4*δ) :
    pairSum δ P * ∑ j, W (P+v) j ^ 2 ≤ C*A*w^4/2 := by
  by_cases hn : W (P+v) = 0
  · simp only [hn,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero,mul_zero];positivity
  obtain ⟨o,k,l,ha,hj⟩ := hw _ hn
  have hm := move hδ hη ha hz
  have hr := hα.trans_le hm.2.2.2.2.2
  refine (mul_le_mul (h o P k l hm) hj (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_
  field_simp

theorem rows (hα : 0 < α) (hC : 1 < C) (hA : 0 ≤ A) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ w : ℝ in atTop, ∀ x, Zone x w → ∀ L [NeZero L],
      step L ≤ η * Ascent.inner x w → ∀ (J : Type) [Fintype J] (W : Site L → J → ℝ),
      Located α η (Ascent.inner x w) A W →
      (∀ P, ∑ j, W P j^2 ≤ A*π) ∧
      (∀ P, W P ≠ 0 → pairSum (Ascent.inner x w) P ≤ C/(2*π*α) * w^4) ∧
      (∀ P v, gap v 0 ≤ η*Ascent.inner x w →
        pairSum (Ascent.inner x w) P * ∑ j, W (P+v) j ^ 2 ≤ C*A*w^4/2) := by
  obtain ⟨η,hη,he⟩ := transverse hα hC
  refine ⟨η/4,by positivity,?_⟩
  filter_upwards [he] with w hh x sx L inst hs J fin W hw
  have hd := inner_pos sx
  have hc := zero_lt_one.trans hC
  have h := hh x sx L (hs.trans (mul_le_mul_of_nonneg_right (by linarith only [hη]) hd.le))
  refine ⟨fun P => ?_,fun P hp => ?_,weighted hw hd hη hα hc hA h⟩
  · by_cases hn : W P = 0
    · simp only [hn,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero]; positivity
    obtain ⟨o,k,l,_,hj⟩ := hw _ hn
    exact hj.trans (mul_le_of_le_one_right (by positivity) (s_range _))
  · obtain ⟨o,k,l,ha,_⟩ := hw _ hp
    have hb := move (p:=P) (z:=0) hd hη (o:=o) (k:=k) (l:=l) (α:=α) (by simpa using ha)
      (by rw [gap_zero];positivity)
    refine (h o P k l hb).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hb.2.2.2.2.2 (by positivity))

end Shear
end Moat
