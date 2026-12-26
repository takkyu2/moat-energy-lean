module

public import Moat.TrayLocal

/-! # A finite difference product rule for squared bounds without a dimension factor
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

structure Quadratic (P : ℝ → E → Prop) : Prop where
  mono : ∀ {B C v}, B ≤ C → P B v → P C v
  join : ∀ {B v w}, P B v → P B w → P (4*B) (v+w)

def Sq (B v : ℝ) := v^2 ≤ B

theorem sq_add {v w : ℝ} (h : v^2 ≤ B) (g : w^2 ≤ C) :
    (v+w)^2 ≤ 2*B+2*C := by linarith only [h,g,sq_nonneg (v-w)]

theorem sq_quad : Quadratic Sq := by
  refine ⟨fun h he => le_trans he h,fun h g => ?_⟩
  exact (sq_add h g).trans_eq (by ring)

theorem ball_add {v w : I → ℝ} (hv : Ball B v) (hw : Ball C w) :
    Ball (2*B+2*C) (v+w) := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)))
  simp only [mul_sum,←sum_add_distrib,Pi.add_apply]
  exact sum_le_sum fun i _ => sq_add le_rfl le_rfl

theorem ball_quad : Quadratic (Ball (I:=I)) := by
  refine ⟨fun h he => le_trans he h,fun h g => ?_⟩
  exact (show _ ≤ _ from ball_add h g).trans_eq (by ring)

theorem At.product {T : ℝ → G → Prop} (ht : Quadratic T) (hb : 0 ≤ B)
    (h : At d P n A x) (hr : At d Q n R x) (f : E → F → G)
    (hc : ∀ v w, P v → Q w → T B (f v w))
    (he : ∀ v v' w w', (1/d) • (f v w-f v' w') =
      f ((1/d) • (v-v')) w + f v' ((1/d) • (w-w'))) :
    At d (T (4^n*B)) n (fun y => f (A y) (R y)) x := by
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

end Tray
end Moat
