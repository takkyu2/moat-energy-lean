module

public import Moat.CoralArc

/-! # One-sided dispersion shift on the diagonal arcs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Coral
open Moat.Chords Moat.Shear Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k p P q : Site L}
    {w t r η θ α B a b x y u v d δ : ℝ}
local notation "𝑉" => volume L
local notation "𝒔" => Chords.s (L:=L)
local notation "𝒄" => Chords.c (L:=L)
local notation "𝒈" => Tariff.band (L:=L)


def slope : ℝ := √(3/4)

theorem slope_sq : slope^2 = 3/4 := sq_sqrt (by norm_num)

theorem slope_range : 1/2 ≤ slope ∧ slope ≤ 1 := by
  have hh : 0 ≤ slope := sqrt_nonneg _
  constructor <;> nlinarith only [hh,slope_sq]

omit [NeZero L] in
theorem near (hη : η ≤ 1/100) (hi : |𝒄 i-1/2| ≤ 3*η) :
    1/3 ≤ 𝒄 i ∧ 1/2 ≤ |𝒔 i| ∧ |(|𝒔 i|-slope)| ≤ 6*η := by
  have h₁ := abs_le.mp hi
  have hu : 1/3 ≤ 𝒄 i := by linarith
  have hv : 𝒄 i ≤ 2/3 := by linarith
  have hs : 1/2 ≤ |𝒔 i| := by
    nlinarith only [cs i,hu,hv,sq_abs (𝒔 i),abs_nonneg (𝒔 i)]
  refine ⟨hu,hs,?_⟩
  have hh : |(|𝒔 i|-slope)| * (|𝒔 i|+slope) = |𝒄 i-1/2| * |𝒄 i+1/2| := by
    rw [←abs_of_nonneg (show 0 ≤ |𝒔 i|+slope by linarith only [hs,slope_range.1]),
      ← abs_mul,← abs_mul]
    apply abs_eq_abs.mpr
    right
    linarith only [cs i,sq_abs (𝒔 i),slope_sq]
  calc
    _ ≤ |(|𝒔 i|-slope)| * (|𝒔 i|+slope) :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hs,slope_range.1])
    _ = _ := hh
    _ ≤ (3*η)*2 := mul_le_mul hi (abs_le.mpr ⟨by linarith,by linarith⟩)
      (abs_nonneg _) ((abs_nonneg _).trans hi)
    _ = _ := by ring

theorem shift_one (hη : η ≤ 1/100) (hi : |𝒄 i-1/2| ≤ 3*η ∧ 𝒔 j * 𝒔 i ≤ 0) :
    stepDist j 0/4 ≤ 𝒄 i - 𝒄 (j-i) := by
  obtain ⟨hc,hs,_⟩ := near hη hi.1
  have hc' := (abs_le.mp (c_range j)).2
  have he := mul_le_mul_of_nonneg_left hs (abs_nonneg (𝒔 j))
  rw [← abs_mul,abs_of_nonpos hi.2] at he
  rw [stepDist,show 𝒄 0 = 1 by simp [Chords.c,angle],
    show 𝒔 0 = 0 by simp [Chords.s,angle],sub_zero,abs_of_nonpos (sub_nonpos.mpr hc'),
    sub_eq_add_neg j i,(trig_sum _ _).1,neg_cos,FarSplit.sine_neg]
  linarith only [he,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hc'),hc',abs_nonneg (𝒔 j)]

theorem shift (hη : η ≤ 1/100) (hk : tight P k η) :
    gap P 0/4 ≤ 𝒈 k - 𝒈 (P-k) := by
  change (stepDist P.1 0 + stepDist P.2 0)/4 ≤
    𝒄 k.1 + 𝒄 k.2 - 1 - (𝒄 (P.1-k.1) + 𝒄 (P.2-k.2) - 1)
  linarith only [shift_one hη hk.1,shift_one hη hk.2]

omit [NeZero L] in
theorem axis (hη : η ≤ 1/100) (hk : tight P k η) (o : Bool) :
    |jac o k-slope| ≤ 6*η := by
  cases o
  · exact (near hη hk.2.1).2.2
  exact (near hη hk.1.1).2.2

theorem reverse (o : Bool) (k : Site L) : jac o (-k) = jac o k := by
  cases o
  · change |𝒔 (-k.2)| = |𝒔 k.2|
    rw [FarSplit.sine_neg,abs_neg]
  change |𝒔 (-k.1)| = |𝒔 k.1|
  rw [FarSplit.sine_neg,abs_neg]

omit [NeZero L] in
theorem slide (o : Bool) (p k : Site L) : |jac o p-jac o k| ≤ gap p k := by
  have hh := (perturb o p k).1
  rw [gap_comm] at hh
  exact abs_le.mpr ⟨by linarith only [hh],by linarith only [(perturb o k p).1]⟩

theorem other (hη : η ≤ 1/100) (hk : tight P k η) (o : Bool) :
    |jac o (P-k)-slope| ≤ 2*gap P 0 + 6*η := by
  refine (abs_sub_le _ (jac o (-k)) _).trans
    (add_le_add ((slide o (P-k) (-k)).trans ?_) ?_)
  · simpa only [zero_add,sub_eq_add_neg] using gap_shift P 0 (-k)
  rw [reverse]
  exact axis hη hk o

end Coral
end Moat
