module

public import Moat.SaffronStep

/-! # Scalar, vector and inverse rules for mixed differences
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Saffron

open Moat.Tray (Sq Ball Quadratic sq_quad ball_quad sq_add allowance allowance_pos)
variable {X : Type} [AddCommGroup X] {Dir : X → Prop}
    {I J : Type} [Fintype I] [Fintype J] {x y z u v : X} {n : ℕ} {a b d t B C D σ : ℝ}
    {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    {A : X → E} {R : X → F} {P : E → Prop} {Q : F → Prop}
    {f g : X → ℝ} {M : X → I → ℝ}
theorem At.product {T : ℝ → G → Prop} (ht : Quadratic T) (hb : 0 ≤ B)
    (h : At Dir d P n A x) (hr : At Dir d Q n R x) (f : E → F → G)
    (hc : ∀ v w, P v → Q w → T B (f v w))
    (he : ∀ v v' w w', (1/d) • (f v w-f v' w') =
      f ((1/d) • (v-v')) w + f v' ((1/d) • (w-w'))) :
    At Dir d (T (4^n*B)) n (fun y => f (A y) (R y)) x := by
  induction n generalizing x A R with
  | zero =>
    rw [pow_zero,one_mul]
    exact hc _ _ h hr
  | succ n ih =>
    have hh : 4^n*B ≤ 4^(n+1)*B := by
      rw [pow_succ];linarith only [show 0 ≤ 4^n*B by positivity]
    refine ⟨(ih h.drop hr.drop).mono (fun _ => ht.mono hh),fun u hu =>
      ⟨(ih (h.walk hu) (hr.walk hu)).mono (fun _ => ht.mono hh),?_⟩⟩
    have ha := (h.walk hu).slide
    rw [show shift d u (fun y => f (A y) (R y)) =
        fun y => f (shift d u A y) (R y) + f (A (y-u)) (shift d u R y) by
      funext y; exact he ..,pow_succ',mul_assoc]
    exact (ih (h.diff hu) hr.drop).add (ih ha (hr.diff hu)) (fun _ _ => ht.join)

theorem At.sq_up (h : At Dir d (Sq B) n f x) (hh : B ≤ C) :
    At Dir d (Sq C) n f x := h.mono (fun _ => sq_quad.mono hh)

theorem At.ball_up (h : At Dir d (Ball B) n M x) (hh : B ≤ C) :
    At Dir d (Ball C) n M x := h.mono (fun _ => ball_quad.mono hh)

theorem sq_pos' (h : At Dir d (Sq B) n f x) : 0 ≤ B := le_trans (sq_nonneg _) h.point
theorem ball_pos (h : At Dir d (Ball B) n M x) : 0 ≤ B :=
  le_trans (sum_nonneg (fun _ _ => sq_nonneg _)) h.point

theorem At.plus (h : At Dir d (Sq B) n f x) (k : At Dir d (Sq C) n g x) :
    At Dir d (Sq (2*B+2*C)) n (fun y => f y+g y) x :=
  h.add k (fun _ _ hv hw => sq_add hv hw)

theorem At.times (h : At Dir d (Sq B) n f x) (k : At Dir d (Sq C) n g x) :
    At Dir d (Sq (4^n*(B*C))) n (fun y => f y*g y) x := by
  refine At.product sq_quad (mul_nonneg (sq_pos' h) (sq_pos' k)) h k (·*·) ?_ ?_
  · intro v w hv hw
    unfold Sq at *
    rw [mul_pow]
    exact mul_le_mul hv hw (sq_nonneg _) (sq_pos' h)
  intro v v' w w'
  simp only [smul_eq_mul]
  ring

theorem At.factor (h : At Dir d (Sq B) n f x) (k : At Dir d (Ball C) n M x) :
    At Dir d (Ball (4^n*(B*C))) n (fun y i => f y*M y i) x := by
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

theorem At.scale (h : At Dir d (Sq B) n f x) (a : ℝ) :
    At Dir d (Sq (a^2*B)) n (fun y => a*f y) x := by
  refine h.map (a*·) ?_ ?_
  · intro v w; simp only [smul_eq_mul]; ring
  intro v hv
  unfold Sq
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

theorem At.scale_vector (h : At Dir d (Ball B) n M x) (a : ℝ) :
    At Dir d (Ball (a^2*B)) n (fun y i => a*M y i) x := by
  refine h.map (fun v i => a*v i) ?_ ?_
  · intro v w;funext i; simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
  intro v hv
  unfold Ball
  simp only [mul_pow,←mul_sum]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

theorem At.inverse {f : X → ℝ} (ha : 0 < a) (hb : 0 ≤ B)
    (h : At Dir d (Sq (B*a^2)) n f x) (hl : ∀ y, Reach Dir n x y → a ≤ f y) :
    At Dir d (Sq (allowance B n/a^2)) n (fun y => (f y)⁻¹) x := by
  induction n generalizing x with
  | zero =>
    rw [At,allowance,Sq,inv_pow,one_div]
    exact (inv_le_inv₀ (pow_pos (ha.trans_le (hl x (here ..))) 2) (pow_pos ha 2)).2
      (pow_le_pow_left₀ ha.le (hl x (here ..)) 2)
  | succ n ih =>
    have hp := allowance_pos hb n
    have h₁ := ih h.drop (fun y hy => hl _ (.inl hy))
    have hh : allowance B n/a^2 ≤ allowance B (n+1)/a^2 := by
      rw [allowance]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
    refine ⟨h₁.sq_up hh,fun u hu => ?_⟩
    have h₂ := ih (h.walk hu) (fun y hy => hl _ (.inr ⟨u,hu,hy⟩))
    refine ⟨h₂.sq_up hh,?_⟩
    have he := (((h.diff hu).times h₁).times h₂.slide).scale (-1)
    refine (he.sq_up ?_).congr ?_
    · rw [allowance]
      apply le_trans _ (div_le_div_of_nonneg_right (le_add_of_nonneg_left hp.le) (sq_nonneg a))
      exact le_of_eq (by field_simp)
    intro y hy
    have hf := (ha.trans_le (hl y (.inl hy))).ne'
    have hg := (ha.trans_le (hl (y-u) (.inr ⟨u,hu,hy.move u⟩))).ne'
    simp only [shift,smul_eq_mul]
    field_simp
    ring

end Saffron
end Moat
