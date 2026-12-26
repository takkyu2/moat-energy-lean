module

public import Moat.TrayProduct

/-! # Multiplication for scalar and vector coefficients on a fixed stencil
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tray

open Moat.Skein Moat.Chords
variable {L : ℕ} [NeZero L] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    {x y z u : Index L} {n : ℕ} {a b d t B C D σ : ℝ}
    {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    {A : Index L → E} {R : Index L → F} {P : E → Prop} {Q : F → Prop}
local notation "𝑉" => volume L

variable {f g : Index L → ℝ} {M : Index L → I → ℝ}

theorem At.sq_up (h : At d (Sq B) n f x) (hh : B ≤ C) :
    At d (Sq C) n f x := h.mono (fun _ => sq_quad.mono hh)

theorem At.ball_up (h : At d (Ball B) n M x) (hh : B ≤ C) :
    At d (Ball C) n M x := h.mono (fun _ => ball_quad.mono hh)

theorem sq_pos' (h : At d (Sq B) n f x) : 0 ≤ B := le_trans (sq_nonneg _) h.point
theorem ball_pos (h : At d (Ball B) n M x) : 0 ≤ B :=
  le_trans (sum_nonneg (fun _ _ => sq_nonneg _)) h.point

theorem At.plus (h : At d (Sq B) n f x) (k : At d (Sq C) n g x) :
    At d (Sq (2*B+2*C)) n (fun y => f y+g y) x :=
  h.add k (fun _ _ hv hw => sq_add hv hw)

theorem At.times (h : At d (Sq B) n f x) (k : At d (Sq C) n g x) :
    At d (Sq (4^n*(B*C))) n (fun y => f y*g y) x := by
  refine At.product sq_quad (mul_nonneg (sq_pos' h) (sq_pos' k)) h k (·*·) ?_ ?_
  · intro v w hv hw
    unfold Sq at *
    rw [mul_pow]
    exact mul_le_mul hv hw (sq_nonneg _) (sq_pos' h)
  intro v v' w w'
  simp only [smul_eq_mul]
  ring

theorem At.factor (h : At d (Sq B) n f x) (k : At d (Ball C) n M x) :
    At d (Ball (4^n*(B*C))) n (fun y i => f y*M y i) x := by
  refine At.product ball_quad (mul_nonneg (sq_pos' h) (ball_pos k)) h k
    (fun v w i => v*w i) ?_ ?_
  · intro v w hv hw
    unfold Ball
    simp only [mul_pow,←mul_sum]
    exact mul_le_mul hv hw (sum_nonneg fun _ _ => sq_nonneg _) (sq_pos' h)
  intro v v' w w'
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem At.scale (h : At d (Sq B) n f x) (a : ℝ) :
    At d (Sq (a^2*B)) n (fun y => a*f y) x := by
  refine h.map (a*·) ?_ ?_
  · intro v w; simp only [smul_eq_mul]; ring
  intro v hv
  unfold Sq
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

theorem At.scale_vector (h : At d (Ball B) n M x) (a : ℝ) :
    At d (Ball (a^2*B)) n (fun y i => a*M y i) x := by
  refine h.map (fun v i => a*v i) ?_ ?_
  · intro v w;funext i; simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
  intro v hv
  unfold Ball
  simp only [mul_pow,←mul_sum]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

end Tray
end Moat
