module

public import Moat.MosaicContact

/-! # Orthogonal local rows of the overlapping block construction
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


structure Windows (L B : ℕ) (I : Type) where
  coord : Site L →+ Site B
  index : Site L → Quad → I
  coeff : Site L → Quad → ℝ

namespace Windows

variable {F : Windows L B I}

def step (F : Windows L B I) (ε : ℝ) (x y : Site L) :=
  Close ε (F.index x) (F.index y) (F.coeff x) (F.coeff y)

structure Valid (F : Windows L B I) (ε : ℝ) : Prop where
  unit : ∀ x, UnitRow (F.coeff x)
  inj : ∀ x y i, F.coord x = F.coord y → F.index x i = F.index y i → x = y
  horiz : F.coord (ex L) = ex B
  vert : F.coord (ey L) = ey B
  dx : ∀ x, F.step ε (x+ex L) x
  dy : ∀ x, F.step ε (x+ey L) x

def rows (F : Windows L B I) (x : Site L) :=
  mode (F.index x) (F.coeff x) (F.coord x)

def lift (F : Windows L B I) (u : Wave X) (f : Site B → Wave X) (x : Site L) :=
  blend u (F.index x) (F.coeff x) (f (F.coord x))

omit [NeZero L] in
theorem orthogonal (h : F.Valid ε) : Lift.Ortho F.rows := by
  intro x y
  by_cases he : x = y
  · subst y;rw [ite_eq_left rfl]; exact mode_at (h.unit _) ..
  rw [ite_eq_right he]
  exact disjoint_mode (fun i => or_iff_not_imp_right.mpr fun hf hi =>
    he (h.inj x y i (not_not.mp hf) hi)) _ _

omit [NeZero L] [NeZero B] [Fintype I] in
theorem Valid.dx' (h : F.Valid ε) (x : Site L) : F.step ε (x-ex L) x := by
  have ht := h.dx (x-ex L)
  rw [sub_add_cancel] at ht
  exact Close.symm ht

omit [NeZero L] [NeZero B] [Fintype I] in
theorem Valid.dy' (h : F.Valid ε) (x : Site L) : F.step ε (x-ey L) x := by
  have ht := h.dy (x-ey L)
  rw [sub_add_cancel] at ht
  exact Close.symm ht

omit [NeZero L] in
theorem apply (F : Windows L B I) (m : Site L → ℂ) (u : Wave (Site B)) (x : Site L) :
    physical F.rows m x (copies (Label I) u) =
      F.lift u (fun i => ann i u) x + m x • copies (Label I) u := by
  rw [physical_apply,rows,mode_copies]
  rfl

end Windows
end Mosaic
end Moat
