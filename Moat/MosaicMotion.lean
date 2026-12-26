module

public import Moat.MosaicTotals

/-! # Local and mean motion bounds retaining the interior coefficient one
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

variable {ψ : Wave (Site B)} {m : Site B → ℂ}
    {A D P G H k v : ℝ}

omit [NeZero L] [NeZero B] in
theorem periodic (h : B ∣ L) (hm : ∀ p, stencil m p = 0) (x : Site L) :
    stencil (fun i => m (proj h i)) x = 0 := by
  simpa only [stencil,map_add,map_sub,horizontal,vertical] using hm (proj h x)

theorem remove (R : ℕ) (h : B ∣ L) (ψ : Wave (Site B)) (hm : ∀ p, stencil m p = 0) :
    stencil (fun i => observed R h m i (joint L ψ)) =
      stencil ((tile R h).lift ψ (fun p => ann p ψ)) := by
  funext x
  have he : (fun i => observed R h m i (joint L ψ)) =
      (fun i => (tile R h).lift ψ (fun p => ann p ψ) i + m (proj h i) • joint L ψ) :=
    funext (fun i => Windows.apply (tile R h) (fun y => m (proj h y)) ψ i)
  rw [he,HC.stencil_add,HC.stencil_vec,periodic h hm,zero_smul,add_zero]

def gradient (R : ℕ) (A : ℝ) := 8*rate R*A

def speed (R B : ℕ) (A G : ℝ) :=
  (G + gradient R A)^2 + fraction R B * (4*G + gradient R A)^2

def bend (R : ℕ) (A H : ℝ) := (4*H + 48*rate R*A)^2

theorem motion_point (hr : 0 < R) (hb : 2*R ≤ B) (h : B ∣ L)
    (hu : ‖ψ‖ = 1) (hm : ∀ p, stencil m p = 0)
    (ha : ∀ p, ‖ann p ψ‖ ≤ A) (x : Site L) :
    ‖stencil (fun i => observed R h m i (joint L ψ)) x‖ ≤
      ‖(tile R h).lift ψ (fun p => ga p ψ) x‖ + gradient R A := by
  rw [remove R h ψ hm]
  have he := Windows.drift (valid hr hb h) (rate_nonneg _) hu (fun p => ann p ψ) ha x
  rw [norm_sub_rev] at he
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl he)

theorem motion_le (hr : 0 < R) (hb : 2*R ≤ B) (h : B ∣ L)
    (hu : ‖ψ‖ = 1) (hm : ∀ p, stencil m p = 0)
    (ha : ∀ p, ‖ann p ψ‖ ≤ A) (hg : ∀ p, ‖ga p ψ‖ ≤ G) :
    motion (observed R h m) (joint L ψ) ≤ volume L * speed R B A G := by
  refine collect_const R h _ (sq_nonneg (G+gradient R A)) (sq_nonneg _) ?_ ?_
  · intro x hx
    refine pow_le_pow_left₀ (norm_nonneg _) ((motion_point hr hb h hu hm ha x).trans
      (add_le_add ?_ le_rfl)) 2
    rw [Windows.lift,(center hr h x hx).single,port_norm hu]
    exact hg _
  · intro x
    refine pow_le_pow_left₀ (norm_nonneg _) ((motion_point hr hb h hu hm ha x).trans
      (add_le_add ?_ le_rfl)) 2
    exact (blend_norm hu _ (partition R h x) _).trans (mul_le_mul_of_nonneg_left (hg _) (by norm_num))

theorem curvature_le (hr : 0 < R) (hb : 2*R ≤ B) (h : B ∣ L)
    (hu : ‖ψ‖ = 1) (hm : ∀ p, stencil m p = 0)
    (ha : ∀ p, ‖ann p ψ‖ ≤ A) (hh : ∀ p, ‖ga2 p ψ‖ ≤ H) :
    curvature (observed R h m) (joint L ψ) ≤ volume L * bend R A H := by
  have hc (k : ℝ) : volume L * k = ∑ _ : Site L, k := by simp [volume,sq]
  rw [hc,curvature,remove R h ψ hm]
  refine sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have he := Windows.drift2 (valid hr hb h) (rate_nonneg _) hu (fun p => ann p ψ) ha x
  rw [norm_sub_rev] at he
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add
    ((blend_norm hu _ (partition R h x) _).trans (mul_le_mul_of_nonneg_left (hh _) (by norm_num))) he)

end Ramp
end Mosaic
end Moat
