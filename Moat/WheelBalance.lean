module

public import Moat.WheelGeom

/-! # Numerical balance between phase volume, density and number of angular scales
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Wheel
open Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan

variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C : ℝ}
    {f g : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}

open Moat.Screen Moat.Bridge
variable {m : ℕ} {H : ℝ} {I : Type} [Fintype I] {Q : I → Site L → ℝ}

open Moat.Ladder


structure Balance (L N j : ℕ) (H r d w : ℝ) : Prop extends Geometry L j H r d w where
  density : (N:ℝ) = r*w*volume L
  length : (j:ℝ)*w ≤ r

variable {e : Balance L N j H r d w}

omit [NeZero L] in
theorem Balance.root (e : Balance L N j H r d w) :
    √N = √r*√w*√(volume L) := by
  have hr := e.toGeometry.rpos
  have hw := e.wpos
  rw [e.density,sqrt_mul (mul_nonneg hr.le hw.le),sqrt_mul hr.le]

omit [NeZero L] in
theorem Balance.steps (e : Balance L N j H r d w) :
    (√j+1)*√w ≤ 2*√r := by
  rw [add_mul,one_mul,two_mul]
  exact add_le_add ((sqrt_mul (Nat.cast_nonneg j) w).symm.le.trans (sqrt_le_sqrt e.length))
    (sqrt_le_sqrt e.span)

omit [NeZero L] in
theorem Balance.width (e : Balance L N j H r d w) : w ≤ √r*d := by
  have hd := e.toGeometry.dpos
  have hr := e.toGeometry.rpos
  have hx := (sqrt_le_sqrt e.square).trans_eq (sqrt_sq hd.le)
  exact e.span.trans ((mul_self_sqrt hr.le).symm.le.trans
    (mul_le_mul_of_nonneg_left hx (sqrt_nonneg _)))

omit [NeZero L] in
theorem Balance.scale (e : Balance L N j H r d w) : (N:ℝ)/(r*d) ≤ √r*volume L := by
  have hd := e.toGeometry.dpos
  have hr := e.toGeometry.rpos
  rw [e.density,div_le_iff₀ (by positivity)]
  have hv : 0 ≤ volume L := by unfold volume;positivity
  linarith only [mul_le_mul_of_nonneg_left e.width (mul_nonneg hr.le hv)]

def load (ψ : Wave (Site L)) (H r w τ : ℝ) :=
  √τ/√(selected r w τ)*Ladder.count ψ H τ

theorem load_sum {rep : Repulsion} (e : Balance L N j H r d w)
    (hc : Cover d m) (hm : m ≤ j) (hψ : State rep N ψ)
    (he : kinetic ψ ≤ H^2*N) :
    ∑ i : Fin m, load ψ H r w (width d i) ≤ 20*√r*√(volume L) := by
  have hr := e.toGeometry.rpos
  have hw := e.wpos
  have hv := volume_pos L
  have h₁ := inverse_sum hc hr hw ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hm) hw.le).trans e.length)
  have h₂ := count_sum hψ e.pos hc.pos he m
  have hs (i : Fin m) : 0 < selected r w (width d i) :=
    e.pos.trans_le (e.low.trans (e.toGeometry.lowest
      (by linarith only [hc.pos,width_base hc.pos i])))
  have ht (i : Fin m) := width_pos hc.pos i
  apply le_of_sq_le_sq _ (by positivity)
  refine (cross_sum (fun i : Fin m => load ψ H r w (width d i))
    (fun i => width d i / selected r w (width d i))
    (fun i => (Ladder.count ψ H (width d i))^2)
    (fun i => (div_pos (ht i) (hs i)).le) (fun _ => sq_nonneg _) ?_).trans
      ((mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_)
  · intro i
    rw [load,mul_pow,div_pow,sq_sqrt (ht i).le,sq_sqrt (hs i).le]
  rw [e.density,mul_pow,mul_pow,sq_sqrt hr.le,sq_sqrt hv.le]
  field_simp
  norm_num

end Wheel
end Moat
