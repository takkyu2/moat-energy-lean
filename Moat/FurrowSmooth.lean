module

public import Moat.QuillFacts
public import Moat.EdgeSend

/-! # Uniform control of the mixed increment of the averaged angular window
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Furrow

open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.EdgeMask Moat.Vane Moat.Quill
variable {L : ℕ} [NeZero L] {Z Y W X : Finset (Site L)}
    {α θ T β ε b t D d u s A : ℝ} {f m : Site L → ℝ} {n : ℕ}
    {k q : Site L} {o : Bool} {z : Size}
local notation "𝚫" => (2*(n:ℝ)*u)

theorem average_bound (hx : 0 < (X.card:ℝ)) (hf : ∀ k, |f k| ≤ A) (n : ℕ) :
    |∑ k, Tray.distribution X n k*f k| ≤ A := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun k => Tray.distribution X n k * A) fun k _ => ?_).trans ?_
  · rw [abs_mul,abs_of_nonneg (Tray.nonnegative X n k)]
    exact mul_le_mul_of_nonneg_left (hf k) (Tray.nonnegative X n k)
  rw [←sum_mul,Tray.probability hx,one_mul]

theorem smooth (hx : 0 < (X.card:ℝ)) (hd : 0 < d)
    (hf : Jet.Smooth (2*d) A (fun _ => True) f) (n : ℕ) :
    Jet.Smooth d A (fun _ => True) (Tray.level X f n) := by
  refine ⟨hf.pos,fun k _ => ?_,fun k q _ _ => ?_,fun k _ => ?_⟩
  · rw [Tray.integrate]
    exact average_bound hx (fun p => hf.size (k+p) trivial) n
  · rw [Tray.integrate,Tray.integrate,←sum_sub_distrib]
    simp only [←mul_sub]
    refine average_bound hx (fun p => (hf.lip (k+p) (q+p) trivial trivial).trans ?_) n
    rw [div_le_div_iff₀ (by positivity) hd]
    have he := mul_le_mul_of_nonneg_left (gap_shift k q p) hf.pos
    linarith only [mul_le_mul_of_nonneg_right he hd.le]
  simp only [Tray.integrate,←sum_sub_distrib,←mul_sub]
  apply average_bound hx _ n
  intro p
  rw [show k+ex L+ey L+p = k+p+ex L+ey L by abel,
    show k+ex L+p = k+p+ex L by abel,show k+ey L+p = k+p+ey L by abel]
  refine (hf.cross _ ⟨trivial,trivial,trivial,trivial⟩).trans ?_
  have := hf.pos
  have hL : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  exact div_le_div_of_nonneg_left hf.pos (by positivity)
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith only [hd]) hL.le) 2)

theorem broad_smooth (hx : 0 < (X.card:ℝ)) (hd : 0 < d) (ha : 2*d ≤ α) (n : ℕ) :
    Jet.Smooth d (1024*10*10) (fun _ => True) (broad X n α) :=
  smooth hx hd (remote_smooth (by positivity) ha) n

end Furrow
end Moat
