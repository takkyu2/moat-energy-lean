module

public import Moat.WheelBalance

/-! # Accounting for the scalar and vector test normalizations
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


def margin (r w : ℝ) := r*w/10^12
def coupling : ℝ := 1/10^10

theorem norm_le (hr : 0 < r) (hw : 0 < w) :
    testNorm r w (margin r w) coupling ≤ 10^21 := by
  rw [testNorm,margin,coupling,show 192*r*w*4000000/(r*w/10^12) =
    192*4000000*10^12 by field_simp]
  apply le_sub_iff_add_le'.mp
  exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

theorem price_le (e : Balance L N j H r d w) (hd : d ≤ τ) (hs : t = selected r w τ) :
    rate τ t (margin r w) coupling*√N ≤ 10^13*√τ*√t*√(volume L) := by
  have hτ := e.toGeometry.dpos.trans_le hd
  have h₀ := e.toGeometry.enough hd
  rw [←hs] at h₀
  have hv := volume_pos L
  have hr := e.toGeometry.rpos
  have hw := e.wpos
  have ht := (e.pos.trans_le e.low).trans_le ((e.toGeometry.lowest hd).trans_eq hs.symm)
  rw [Ladder.rate,margin,coupling]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow (10^13*√τ),mul_pow (10^13:ℝ),
    sq_sqrt (by positivity),sq_sqrt (Nat.cast_nonneg _),sq_sqrt hτ.le,sq_sqrt ht.le,
    sq_sqrt hv.le,e.density]
  field_simp
  linarith only [h₀,mul_pos hτ ht]

def amount (ψ : Wave (Site L)) (H r d w τ : ℝ) :=
  √r*volume L*weight d τ + √(volume L)*load ψ H r w τ + (Ladder.count ψ H τ)^2/(r*d)

theorem amount_sum {rep : Repulsion} (e : Balance L N j H r d w)
    (hc : Cover d m) (hm : m ≤ j) (hψ : State rep N ψ)
    (he : kinetic ψ ≤ H^2*N) :
    ∑ i : Fin m, amount ψ H r d w (width d i) ≤ 100*√r*volume L := by
  have hr := e.toGeometry.rpos
  have hd := e.toGeometry.dpos
  have hv := volume_pos L
  simp only [amount,sum_add_distrib,←sum_div,←mul_sum]
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (weight_sum hc) (by positivity))
    (mul_le_mul_of_nonneg_left (load_sum e hc hm hψ he) (by positivity)))
    (div_le_div_of_nonneg_right (count_sum hψ e.pos hd he m) (by positivity))).trans ?_
  rw [show √(volume L)*(20*√r*√(volume L))=20*√r*volume L by
    rw [←mul_assoc,mul_comm (√(volume L)) _,mul_assoc,mul_self_sqrt hv.le],
    mul_div_assoc]
  linarith only [e.scale,show 0 ≤ √r*volume L by positivity]

end Wheel
end Moat
