module

public import Moat.CressIntegral

/-! # Rotate the clipped response and retain the original quadrature on every axis
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cress
open Contour LZ Tiles Ribbon Chords
open Shear hiding Arc
open Drift hiding step radial
variable {L : ℕ} [NeZero L] {K P v ζ : Site L} {o i : Bool}
    {x w α B p r t a b c d : ℝ} {q k m : Momentum}
set_option exponentiation.threshold 5000

open MeasureTheory Fiber
variable {e : Contour.Arc} {u : ℝ × ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑭" => Balsa.finite
local notation "𝑸" => Contour.arc e (Prod.fst u)
local notation "𝒕" => radialIndex w K
local notation "𝑯" => Hit x L (p^6) (1/p) w e u K
local notation "𝑶" => Loam.cut p w

open Balsa
variable {z : Quill.Size}
local notation "𝑺" => spin L o i
local notation "𝜎" => z.σ
local notation "𝒘" => z.w
local notation "𝓒" => Loam.cut p z.w

def weight (p w : ℝ) (o : Bool) (v : Site L) :=
  if Loam.cut p w v then Wren.target w o v else 0

def diag (p w : ℝ) (o : Bool) (ζ v : Site L) :=
  weight p w o v ^ 2*(Tiles.bare (ζ-v) (Tariff.band v)-Lime.rate w (jac o v))

omit [NeZero L] in
theorem twice (o i : Bool) (K : Site L) :
    spin L o i (spin L o i K) = K := by
  cases o <;> cases i <;> simp [spin,Shear.turn,Side.turn]

theorem preserve (p w : ℝ) (o i : Bool) (v : Site L) :
    Loam.cut p w (spin L o i v) ↔ Loam.cut p w v :=
  ⟨fun h => by simpa only [twice] using spin_cut o i h,spin_cut o i⟩

theorem spin_value (w : ℝ) (o i : Bool) (v : Site L) :
    Offset.value w (spin L o i v) = Wren.target w o v := by
  rw [Wren.center]
  change Contour.radial (4*π*jac false (spin L o i v)) (Duet.band (spin L o i v)/w) = _
  rw [spin_jac,spin_band]
  rfl

theorem rotate (p w : ℝ) (o i : Bool) (ζ : Site L) :
    normAvg w (diag p w o ζ) = normAvg w (sample p w (spin L o i ζ)) := by
  rw [normAvg,normAvg,←Equiv.sum_comp (spin L o i).toEquiv (sample p w (spin L o i ζ))]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  change diag p w o ζ v = sample p w (spin L o i ζ) (spin L o i v)
  rw [sample,diag,weight,preserve,spin_value,Balsa.rotate]
  split <;> simp

theorem diagonal (h : Scale x L (p^6) (1/p) w) (hz : height ζ ≤ w)
    (hj : jac o ζ ≤ x^360) :
    |normAvg w (diag p w o ζ) - 2*B₁| ≤ 8*(x^6*π) + deficit p LZ.first := by
  obtain ⟨i,hi⟩ := Balsa.select h hz hj
  rw [rotate p w o i]
  exact first h hi

omit [NeZero L] in
theorem weight_bound (hp : 0 < p) (w : ℝ) (o : Bool) (v : Site L) :
    weight p w o v ^ 2 ≤ 1 := by
  rw [weight]
  split
  next h =>
    have hh := Flax.response hp h o
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  norm_num

omit [NeZero L] in
theorem weight_pos (hp : 0 < p) (w : ℝ) (o : Bool) (v : Site L) :
    0 ≤ weight p w o v := by
  rw [weight]
  split
  next h =>
    have hh := (by positivity : 0 < p^6).trans_le (h.1.1 o)
    rw [Wren.center]
    exact (Contour.radial_pos (by positivity) _).le
  exact le_rfl

end Cress
end Moat
