module

public import Moat.JetProjection

/-! # Difference quotient and mixed increments for the translated window
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Jet
open Moat.Chords Moat.SpanPair Moat.Cloud Moat.Pane Moat.Across Moat.Spectral

variable {L : ℕ} [NeZero L] {k q p l z i : Site L} {x y w : ZMod L}
    {u v ρ τ t r d h A B : ℝ} {Z : Finset (Site L)}
    {f m : Site L → ℝ}

variable {δ : ℝ}


def dy (Z : Finset (Site L)) (q : Site L) :=
  (Pane.kernel Z (q+ey L)-Pane.kernel Z q)/pitch L

theorem lpitch (L : ℕ) [NeZero L] : 1 ≤ L*pitch L := by
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [pitch,mul_div_cancel₀ _ hL.ne']
  linarith only [pi_gt_three]

theorem dy_size (hz : Frame r Z) (q : Site L) : |dy Z q| ≤ 128/r := by
  have hv := pitch_pos L
  have hr := hz.1
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [dy,abs_div,abs_of_pos hv]
  refine (div_le_div_of_nonneg_right (hz.steps q).2.1 hv.le).trans ?_
  field_simp
  linarith only [lpitch L]

theorem dy_step (hz : Frame r Z) (j : Site L)
    (hj : Jump Z j (128/(r*L))) (q : Site L) :
    |dy Z (q+j)-dy Z q| ≤ 128^2/(r^2*L) := by
  have hv := pitch_pos L
  have hr := hz.1
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hx (x : Site L) : |soften Z (Cloud.base Z) 1 x| ≤ 1 := by
    have hu := soften_unit Z (base_unit Z) 1 x
    exact (abs_of_nonneg hu.1).trans_le hu.2
  rw [dy,dy,←sub_div,abs_div,abs_of_pos hv]
  refine (div_le_div_of_nonneg_right (Jump.twice hz.pos (by positivity) hj
    hz.2.2.2.2 hx q) hv.le).trans ?_
  field_simp
  linarith only [lpitch L]

theorem dy_lip (hz : Frame r Z) (k q : Site L) :
    |dy Z k-dy Z q| ≤ 65536*gap k q/r^2 := by
  have := hz.1
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  exact (lipschitz (by positivity : 0 ≤ 128^2/(r^2*L)) (dy_step hz _ hz.2.2.2.1)
    (dy_step hz _ hz.2.2.2.2) k q).trans_eq (by field_simp;ring)

omit [NeZero L] in
theorem mixed (hz : 0 < (Z.card:ℝ)) (hb : 0 ≤ B)
    (hx : Jump Z (ex L) B) (hy : Jump Z (ey L) B)
    (hf : ∀ x, |f x| ≤ 1) (k : Site L) :
    let F := Cloud.avg Z (Cloud.avg Z (Cloud.avg Z f))
    let a := fun q => F (q+ey L)-F q
    |a (k+ex L+ey L)-a (k+ex L)-(a (k+ey L)-a k)| ≤ B^3 := by
  dsimp only
  have hi (x : Site L) :
      |Cloud.avg Z f (x+ey L)-Cloud.avg Z f x| ≤ B :=
    (hy.diff hz zero_le_one hf x).trans_eq (mul_one _)
  have he (x : Site L) :
      |Cloud.avg Z (fun q => Cloud.avg Z f (q+ey L)-Cloud.avg Z f q) (x+ey L) -
       Cloud.avg Z (fun q => Cloud.avg Z f (q+ey L)-Cloud.avg Z f q) x| ≤ B*B :=
    hy.diff hz hb hi x
  let g := Cloud.avg Z f
  let v := fun x => g (x+ey L)-g x
  have hh (x : Site L) :
      Cloud.avg Z (Cloud.avg Z (Cloud.avg Z f)) (x+ey L) -
      Cloud.avg Z (Cloud.avg Z (Cloud.avg Z f)) x = Cloud.avg Z (Cloud.avg Z v) x := by
    rw [avg_commute]
    simp only [avg_commute Z (ey L) (Cloud.avg Z f)]
    rfl
  rw [hh,hh,hh,hh,avg_commute,avg_commute Z (ey L) _ k]
  exact (hx.diff hz (mul_nonneg hb hb) he k).trans_eq (by ring)

theorem dy_mixed (hz : Frame r Z) (q : Site L) :
    |dy Z (q+ex L+ey L)-dy Z (q+ex L) - (dy Z (q+ey L)-dy Z q)| ≤
      128^3/(r^3*L^2) := by
  have hv := pitch_pos L
  have hr := hz.1
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  simp only [dy,←sub_div]
  rw [abs_div,abs_of_pos hv]
  refine (div_le_div_of_nonneg_right
    (mixed (f:=Cloud.base Z) hz.pos (by positivity) hz.2.2.2.1 hz.2.2.2.2
      (fun x => (abs_of_nonneg (base_unit Z x).1).trans_le (base_unit Z x).2) q)
      hv.le).trans ?_
  field_simp
  linarith only [lpitch L]

end Jet
end Moat
