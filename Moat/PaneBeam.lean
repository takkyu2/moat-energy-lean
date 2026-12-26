module

public import Moat.PaneMask

/-! # Bilinear differences along a line of fixed total momentum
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


def Regular (r : ℝ) (f : Site L → ℝ) :=
  (∀ k, |f (k+ex L)-f k| ≤ 1000/(r*L)) ∧
  (∀ k, |f (k+ey L)-f k| ≤ 1000/(r*L)) ∧
  ∀ k, |f (k+ex L+ey L)-f (k+ex L) - (f (k+ey L)-f k)| ≤ 200000/(r*L)^2

omit [NeZero L] in
theorem Regular.flip (hf : Regular r f) (P : Site L) :
    Regular r (fun q => f (P-q)) := by
  constructor
  · intro k
    rw [abs_sub_comm]
    simpa only [show P-(k+ex L)+ex L=P-k by abel] using hf.1 (P-(k+ex L))
  constructor
  · intro k
    rw [abs_sub_comm]
    simpa only [show P-(k+ey L)+ey L=P-k by abel] using hf.2.1 (P-(k+ey L))
  intro k
  have h := hf.2.2 (P-(k+ex L+ey L))
  rw [show P-(k+ex L+ey L)+ex L = P-(k+ey L) by abel,
    show P-(k+ey L)+ey L=P-k by abel,
    show P-(k+ex L+ey L)+ey L = P-(k+ex L) by abel] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  ring

def beam (Z : Finset (Site L)) (f g : Site L → ℝ) (P i q : Site L) :=
  angular f g P q * Pane.kernel Z (q-i)

theorem beam_lip (hz : Frame r Z) (hf : Tame r f) (hg : Tame r g)
    (P i q k : Site L) :
    |beam Z f g P i k-beam Z f g P i q| ≤ 1100*gap k q/r := by
  rw [beam,beam]
  refine (abs_sub_le _ (angular f g P q * Pane.kernel Z (k-i)) _).trans ?_
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
  refine (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (limits _ _)).trans
    (angular_change hz.1 hf hg P q k)) ((mul_le_of_le_one_left (abs_nonneg _)
    (angular_unit hf hg P q)).trans (hz.lip _ _))).trans ?_
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ hz.1.le
  simp only [sub_eq_add_neg]
  linarith only [gap_shift k q (-i),gap_nonneg k q]

theorem beam_regular (hz : Frame r Z) (hf : Tame r f) (hg : Tame r g)
    (P i : Site L) : Regular r (beam Z f g P i) := by
  have ht : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hr := hz.1
  have hp : 0 < r*L := by positivity
  constructor
  · intro k
    rw [beam,beam,x_fixed hf hg,←mul_sub,abs_mul,add_sub_right_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) (angular_unit hf hg P k)).trans
      ((hz.steps _).1.trans (div_le_div_of_nonneg_right (by norm_num) hp.le))
  constructor
  · intro k
    rw [beam,beam]
    refine (abs_sub_le _ (angular f g P k * Pane.kernel Z (k+ey L-i)) _).trans ?_
    rw [←sub_mul,←mul_sub,abs_mul,abs_mul,add_sub_right_comm k (ey L)]
    refine (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (limits _ _)).trans
      (y_change hr hf hg P k)) ((mul_le_of_le_one_left (abs_nonneg _)
      (angular_unit hf hg P k)).trans (hz.steps _).2.1)).trans ?_
    rw [←add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hp.le
  intro k
  have hu := (hz.steps (k-i)).2.2
  have hx := (hz.steps (k-i+ey L)).1
  rw [add_right_comm (k-i) (ey L)] at hx
  let K := Pane.kernel Z
  have h₁ : |(angular f g P (k+ey L)-angular f g P k) *
      (K (k-i+ex L+ey L)-K (k-i+ey L))| ≤ 800/(r*L)*(128/(r*L)) := by
    rw [abs_mul]
    exact mul_le_mul (y_change hr hf hg P k) hx (abs_nonneg _) (by positivity)
  have h₂ := mul_le_of_le_one_left (b:=|K (k-i+ex L+ey L)-K (k-i+ex L) -
    (K (k-i+ey L)-K (k-i))|) (abs_nonneg _) (angular_unit hf hg P k)
  have h₃ := h₂.trans hu
  rw [←abs_mul] at h₃
  have hm := (abs_add_le ..).trans (add_le_add h₁ h₃)
  simp only [beam,show angular f g P (k+ex L+ey L) = angular f g P (k+ey L) by
    rw [add_right_comm,x_fixed hf hg],x_fixed hf hg,add_sub_right_comm k (ex L) i,
    add_sub_right_comm k (ey L) i,add_sub_right_comm (k+ex L) (ey L) i]
  refine le_trans (le_of_eq ?_) (hm.trans ?_)
  · unfold K;congr 1;ring
  field_simp
  norm_num

end Pane
end Moat
