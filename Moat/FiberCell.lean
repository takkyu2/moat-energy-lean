module

public import Moat.FiberStability

/-! # Sharp lattice cells on odd and even tori
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fiber
open MeasureTheory Moat.Contour Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k q : Site L} {e : Arc}
    {α δ ε η A B C d ρ w a b c r t x y z u v : ℝ}
open Moat.Chords Moat.Shear
variable {o : Bool} {F : Site L → ℝ}

theorem cell_range (hx : x ∈ cell i) : |x| ≤ π := by
  have hi : (((i+Atlas.center L).val:ℝ)+1) ≤ L := by exact_mod_cast ZMod.val_lt _
  have h := mul_le_mul_of_nonneg_left hi (step_pos L).le
  rw [Atlas.width,mul_add,mul_one] at h
  exact abs_le.mpr ⟨(node_mem i).1.trans hx.1,by
    have ht := hx.2
    rw [node] at ht
    linarith only [ht,h]⟩

theorem cell_error (hx : x ∈ cell i) :
    |cos x - Chords.c i| ≤ 2*step L ∧ |(|sin x|-|Chords.s i|)| ≤ 2*step L := by
  have h : |x-actual i| ≤ 2*step L := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (actual_close i),hx.1,hx.2,step_pos L]
  rw [←(actual_trig i).1,←(actual_trig i).2]
  exact ⟨(abs_cos_sub_cos_le ..).trans h,
    (abs_abs_sub_abs_le_abs_sub ..).trans ((abs_sin_sub_sin_le ..).trans h)⟩

theorem band_error (hx : x ∈ cell i) (hy : y ∈ cell j) :
    |g (x,y) - g (momentum (i,j))| ≤ 4*step L := by
  change |cos x+cos y-1-(Chords.c i+Chords.c j-1)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (cell_error hx).1,abs_le.mp (cell_error hy).1]

def Far (α B w : ℝ) (k : Site L) :=
  (∀ o, α ≤ jac o k) ∧ height k ≤ B*w

structure Mesh (L : ℕ) (α B w ρ : ℝ) : Prop where
  alpha : 0 < α
  width : 0 < w
  range : 0 < B
  small : 8*(B*w+2*step L) ≤ α^2
  accurate : 2*(B*w+2*step L) ≤ ρ*α
  vertical : 4*step L ≤ ρ*w
  sine : 2*step L ≤ ρ

omit [NeZero L] in
theorem upper_cos (h : 0 < α) (hi : α ≤ |Chords.s i|) :
    Chords.c i ≤ 1 - α^2/2 := by
  have he := pow_le_pow_left₀ h.le hi 2
  rw [sq_abs] at he
  linarith only [he,cs i,sq_nonneg (Chords.c i-1)]

theorem interior (h : Mesh L α B w ρ) (hk : Far α B w (i,j)) (hx : x ∈ cell i) :
    0 < cos x ∧ cos x < 1 := by
  have hi := upper_cos (i:=i) h.alpha (hk.1 true)
  have hj := upper_cos (i:=j) h.alpha (hk.1 false)
  have he : |Chords.c i+Chords.c j-1| ≤ B*w := hk.2
  constructor <;> linarith only [hi,hj,abs_le.mp he,abs_le.mp (cell_error hx).1,h.small,
    mul_pos h.range h.width,sq_pos_of_pos h.alpha]

end Fiber
end Moat
