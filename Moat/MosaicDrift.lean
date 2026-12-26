module

public import Moat.MosaicFrame

/-! # The error of transporting the two finite-difference operators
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

namespace Windows
variable {F : Windows L B I}


omit [NeZero L] in
theorem fringe {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : Site L → E) (x : Site L) {b : ℝ}
    (hc : f x = 0) (h₁ : ‖f (x+ex L)‖ ≤ b) (h₂ : ‖f (x-ex L)‖ ≤ b)
    (h₃ : ‖f (x+ey L)‖ ≤ b) (h₄ : ‖f (x-ey L)‖ ≤ b) :
    ‖stencil f x‖ ≤ 2*b := by
  rw [stencil,hc,sub_zero,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
      (add_le_add h₁ h₂)) h₃)) h₄)) (by norm_num)).trans_eq ?_
  ring

omit [NeZero L] [NeZero B] [Fintype X] [Fintype I] in
theorem coord_stencil (h : F.Valid ε) (f : Site B → Wave X) (x : Site L) :
    stencil (fun i => f (F.coord i)) x = stencil f (F.coord x) := by
  simp only [stencil,map_add,map_sub,h.horiz,h.vert]

omit [NeZero L] [NeZero B] [Fintype X] in
theorem drift (h : F.Valid ε) (hε : 0 ≤ ε) (hu : ‖u‖ = 1) (f : Site B → Wave X)
    (ha : ∀ x, ‖f x‖ ≤ a) (x : Site L) :
    ‖stencil (F.lift u f) x - F.lift u (stencil f) x‖ ≤ 8*ε*a := by
  let g := blend u (F.index x) (F.coeff x)
  have hd (y : Site L) (hy : F.step ε y x) :
      ‖F.lift u f y - g (f (F.coord y))‖ ≤ 4*(ε*a) :=
    (blend_close hu hy _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ha _) hε) (by norm_num))
  change ‖stencil (F.lift u f) x - g (stencil f (F.coord x))‖ ≤ _
  rw [←coord_stencil h,←HC.stencil_map,←HC.stencil_sub]
  exact (fringe (fun y => F.lift u f y - g (f (F.coord y))) x
    (sub_self _) (hd _ (h.dx x)) (hd _ (h.dx' x))
    (hd _ (h.dy x)) (hd _ (h.dy' x))).trans_eq (by ring)

omit [NeZero L] [NeZero B] [Fintype X] in
theorem drift2 (h : F.Valid ε) (hε : 0 ≤ ε) (hu : ‖u‖ = 1) (f : Site B → Wave X)
    (ha : ∀ x, ‖f x‖ ≤ a) (x : Site L) :
    ‖stencil (stencil (F.lift u f)) x - F.lift u (stencil (stencil f)) x‖ ≤
      48*ε*a := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (stencil (F.lift u (stencil f)) x) _).trans ?_
  rw [←HC.stencil_sub]
  exact (add_le_add (HC.stencil_small _ (drift h hε hu f ha) x)
    (drift h hε hu _ (HC.stencil_small f ha) x)).trans_eq (by ring)

end Windows
end Mosaic
end Moat
