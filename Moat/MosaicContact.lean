module

public import Moat.MosaicDiagonal

/-! # Contact errors in the interior and in the transition strips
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


def localOp (s : Quad → I) (c : Quad → ℝ) (x : X) (z : ℂ) :=
  lower (mode s c x) + z • (1 : Module.End ℂ (Wave (Space I X)))

theorem expand_contact (s : Quad → I) (c : Quad → ℝ) (x : X) (z : ℂ) (u : Wave X) :
    localOp s c x z (localOp s c x z (copies (Label I) u)) =
      lower (mode s c x) (lower (mode s c x) (copies (Label I) u)) +
      (2*z) • blend u s c (ann x u) + z^2 • copies (Label I) u := by
  simp only [localOp,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,
    map_add,map_smul,smul_add,mode_copies]
  module

theorem contact_main (h : Main c) (s : Quad → I) (x : X) (z : ℂ) (u : Wave X) :
    localOp s c x z (localOp s c x z (copies (Label I) u)) =
      port u (cell s main) (coincide z x u) := by
  rw [expand_contact,mode_copies,h.single,mode_lower,coincide_apply]
  simp [h _,ite_smul,addr,port_ann,port_self]

theorem contact_edge (hu : ‖u‖ = 1) (s : Quad → I) (h : UnitRow c) (x : X) (z : ℂ) :
    ‖localOp s c x z (localOp s c x z (copies (Label I) u))‖ ≤
      ‖coincide z x u‖ + 16*‖ann x u‖^2 + 10*‖z‖*‖ann x u‖ := by
  have hx :
      ‖(2*z) • (blend u s c (ann x u) - blend u s (squares c) (ann x u))‖ ≤
        10*‖z‖*‖ann x u‖ := by
    rw [norm_smul,norm_mul,Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add
      (blend_norm hu s h _) (square_norm hu s h _))) (by positivity)).trans_eq ?_
    ring
  rw [expand_contact]
  refine le_trans (le_of_eq (congrArg norm ?_))
    ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
      (add_le_add (square_norm hu s h (coincide z x u)) (off hu s h x))) hx))
  rw [coincide_apply,map_add,map_add,map_smul,map_smul,square_self _ _ h,smul_sub]
  abel

end Mosaic
end Moat
