module

public import Moat.MosaicRamp

/-! # A concrete partition for every multiple of the small torus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Mosaic
open Moat.Bath
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {L B K : ℕ} [NeZero L] [NeZero B]
    {u v : Wave X} {i j : I} {x y : X} {a b c t n : ℝ}

open Moat.Graft
variable {s r : Quad → I} {c d : Quad → ℝ} {z : ℂ} {ε : ℝ}

namespace Ramp
variable {R : ℕ} {p : ZMod B}

def proj (h : B ∣ L) : Site L →+ Site B :=
  let f := (ZMod.castHom h (ZMod B)).toAddMonoidHom
  f.prodMap f

def tile (R : ℕ) (h : B ∣ L) : Windows L B (Site L) where
  coord := proj h
  index x i := (x.1 - disp L R (proj h x).1 i.1, x.2 - disp L R (proj h x).2 i.2)
  coeff x i := weight R (proj h x).1 i.1 * weight R (proj h x).2 i.2

def good (R : ℕ) (p : Site B) := inside R p.1 ∧ inside R p.2

omit [NeZero L] [NeZero B] in
theorem center (hr : 0 < R) (h : B ∣ L) (x : Site L) (hx : good R (proj h x)) :
    Main ((tile R h).coeff x) := by
  rintro ⟨i,j⟩
  cases i <;> cases j <;> simp [tile,middle hr hx.1,middle hr hx.2,main]

omit [NeZero L] [NeZero B] in
theorem horizontal (h : B ∣ L) : proj h (ex L) = ex B := by
  exact Prod.ext (map_one (ZMod.castHom h (ZMod B))) (map_zero (ZMod.castHom h (ZMod B)))

omit [NeZero L] [NeZero B] in
theorem vertical (h : B ∣ L) : proj h (ey L) = ey B := by
  exact Prod.ext (map_zero (ZMod.castHom h (ZMod B))) (map_one (ZMod.castHom h (ZMod B)))

omit [NeZero L] [NeZero B] in
theorem partition (R : ℕ) (h : B ∣ L) (x : Site L) : UnitRow ((tile R h).coeff x) := by
  unfold UnitRow Quad
  rw [Fintype.sum_prod_type]
  simp only [tile,mul_pow,←Finset.mul_sum,unit,mul_one]

omit [NeZero L] [NeZero B] in
theorem unique (R : ℕ) (h : B ∣ L) (x y : Site L) (i : Quad)
    (ha : (tile R h).coord x = (tile R h).coord y)
    (hb : (tile R h).index x i = (tile R h).index y i) : x = y := by
  change proj h x = proj h y at ha
  simp only [tile,ha,Prod.mk.injEq,sub_left_inj] at hb
  exact Prod.ext hb.1 hb.2

omit [NeZero L] in
theorem adjacentX (hr : 0 < R) (hb : 2*R ≤ B) (h : B ∣ L) (x : Site L) :
    (tile R h).step (rate R) (x+ex L) x := by
  intro i
  simp only [tile,map_add,horizontal]
  simp only [ex,Prod.fst_add,Prod.snd_add,add_zero]
  constructor
  · rw [←sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (size ..)).trans (slope ..)
  · refine or_iff_not_imp_left.mpr fun h₁ => or_iff_not_imp_left.mpr fun h₂ => ?_
    rw [carry L hr hb _ _ (left_ne_zero_of_mul h₁) (left_ne_zero_of_mul h₂),add_sub_add_right_eq_sub]

omit [NeZero L] in
theorem adjacentY (hr : 0 < R) (hb : 2*R ≤ B) (h : B ∣ L) (x : Site L) :
    (tile R h).step (rate R) (x+ey L) x := by
  intro i
  simp only [tile,map_add,vertical]
  simp only [ey,Prod.fst_add,Prod.snd_add,add_zero]
  constructor
  · rw [←mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (size ..)).trans (slope ..)
  · refine or_iff_not_imp_left.mpr fun h₁ => or_iff_not_imp_left.mpr fun h₂ => ?_
    rw [carry L hr hb _ _ (right_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₂),add_sub_add_right_eq_sub]

omit [NeZero L] in
theorem valid (hr : 0 < R) (hb : 2*R ≤ B) (h : B ∣ L) : (tile R h).Valid (rate R) :=
  ⟨partition R h, unique R h, horizontal h, vertical h, adjacentX hr hb h, adjacentY hr hb h⟩

end Ramp
end Mosaic
end Moat
