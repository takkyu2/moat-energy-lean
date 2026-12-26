module

public import Moat.PlateauSum

/-! # Inner and outer radii of the smoothed overlap
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Plateau
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
local notation "𝒴" => disk L r
local notation "𝒲" => disk L (r+16*s)

structure Window (s r ε : ℝ) (Z : Finset (Site L)) : Prop where
  frame : Pane.Frame s Z
  wide : s ≤ r
  pos : 0 < ((disk L r).card:ℝ)
  rel : ((disk L (r+16*s)).card:ℝ) ≤ (1+ε)*(disk L r).card
  small : ε ≤ 1

theorem window (L : ℕ) [NeZero L] (hn : 1 ≤ n) (hn' : 150000 ≤ n*ε) (he : 0 < ε)
    (he' : ε ≤ 1) (hs : 0 < s) (hr : shellRadius s n ≤ 1/20) (hl : 1 ≤ s*L) :
    ∃ r, shellRadius s n ≤ r ∧ r+16*s ≤ 2*shellRadius s n ∧ Window s r ε (pieces L s) := by
  obtain ⟨u,hu,hu',hc⟩ := disks L hn hn' he hs hr hl
  have hh := radius_le hn hs
  have hf := Pane.frame hs (hh.trans hr) hl
  refine ⟨u,hu,hu',hf,hh.trans hu,?_,hc,he'⟩
  exact hf.pos.trans_le (Nat.cast_le.mpr (card_le_card
    (hf.admissible.2.2.1.trans (disk_mono _ (hh.trans hu)))))

theorem rotate (x y z : ZMod L) :
    stepDist (x+z) (y+z) ≤ 3/2*stepDist x y := by
  have h : |c z|+|Chords.s z| ≤ 3/2 := by
    have he : |c z|^2+|Chords.s z|^2 = 1 := by rw [sq_abs,sq_abs,add_comm,cs]
    nlinarith only [he,sq_nonneg (|c z|-|Chords.s z|)]
  rw [stepDist,stepDist,c_sum,c_sum,(trig_sum _ _).2,(trig_sum _ _).2]
  rw [show c x*c z-Chords.s x*Chords.s z-(c y*c z-Chords.s y*Chords.s z) =
      (c x-c y)*c z-(Chords.s x-Chords.s y)*Chords.s z by ring]
  have he : c x*Chords.s z+Chords.s x*c z-(c y*Chords.s z+Chords.s y*c z) =
      (Chords.s x-Chords.s y)*c z+(c x-c y)*Chords.s z := by ring
  rw [he]
  refine (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_
  simp only [abs_mul]
  linarith only [mul_le_mul_of_nonneg_right h (add_nonneg (abs_nonneg (c x-c y))
    (abs_nonneg (Chords.s x-Chords.s y)))]

theorem shift (k q p : Site L) : gap (k+p) (q+p) ≤ 3/2*gap k q := by
  rw [gap,gap,mul_add]
  exact add_le_add (rotate ..) (rotate ..)

theorem back_step (k z : Site L) : gap (k-z) k ≤ 3/2*gap z 0 := by
  simpa only [sub_eq_add_neg,zero_add,add_comm (-z),gap_neg] using shift (-z) 0 k

theorem center (h : Window s r ε Z) (hk : gap k 0 ≤ 10*s) :
    Cloud.avg 𝒴 (Cloud.base 𝒲) k = 1 := by
  rw [Cloud.avg,div_eq_iff h.pos.ne',one_mul]
  conv => rhs;rw [←mul_one ((disk L r).card:ℝ),←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro z hz
  have he := shift k 0 (-z)
  rw [zero_add,←sub_eq_add_neg] at he
  apply ite_eq_left
  exact mem_filter.mpr ⟨mem_univ _,by linarith only [h.frame.1,hk,(mem_filter.mp hz).2,he,gap_tri (k-z) (-z) 0,gap_neg z]⟩

theorem interior (h : Window s r ε Z) (j : ℕ) (hk : gap k 0 + 3/2*j*s ≤ 10*s) :
    soften Z (Cloud.avg 𝒴 (Cloud.base 𝒲)) j k = 1 := by
  induction j generalizing k with
  | zero => exact center h (by simpa using hk)
  | succ j ih =>
    rw [soften,Cloud.avg,div_eq_iff h.frame.pos.ne',one_mul]
    conv => rhs;rw [←mul_one (Z.card:ℝ),←nsmul_eq_mul,←sum_const]
    apply sum_congr rfl
    intro z hz
    apply ih
    push_cast at hk
    linarith only [hk,gap_tri (k-z) k 0,back_step k z,(mem_filter.mp (h.frame.admissible.2.2.1 hz)).2]

theorem zone (h : Pane.Frame s Z) (j : ℕ)
    (hk : soften Z (Cloud.base 𝒴) j k ≠ 0) : gap k 0 ≤ r+2*j*s := by
  induction j generalizing k with
  | zero =>
    have hx : k ∈ 𝒴 := by_contra fun hn => hk (by simp [soften,Cloud.base,hn])
    simpa using (mem_filter.mp hx).2
  | succ j ih =>
    rw [soften,Cloud.avg,div_eq_mul_inv] at hk
    obtain ⟨w,hw,hn⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hk)
    push_cast
    linarith only [ih hn,gap_tri k (k-w) 0,gap_comm k (k-w),gap_back k w,
      (mem_filter.mp (h.admissible.2.2.1 hw)).2]

end Plateau
end Moat
