module

public import Moat.CressRow
public import Moat.CressCompare

/-! # The actual signed bare diagonal has the first integral of the independent specification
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

def sample (p w : ℝ) (ζ K : Site L) :=
  if Loam.cut p w K then Offset.value w K ^ 2*Balsa.row w ζ K else 0

theorem accurate (p w : ℝ) (hz : ‖land ζ-Q‖ ≤ x^350) :
    Fits x p w (sample p w ζ) LZ.first := by
  refine ⟨fun K hk => by_contra fun hh => hk (by simp [sample,hh]),?_⟩
  intro e u K h hk
  have hx := h.pos
  have hh := row h hk hz
  have hm := Cress.finite_bound h hk
  have hp : |Offset.value w K^2| ≤ 1 := Gauge.contact_site h
  rw [sample,ite_eq_left hk]
  constructor
  · rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hp).trans ?_
    refine le_trans (b:=1/x^5+1) ?_ ?_
    · linarith only [hm,hh,h.cap 15,
        abs_sub_abs_le_abs_sub (Balsa.row w ζ K) (Balsa.finite (arc e u.1) u.2)]
    field_simp
    have hl : x^5 ≤ x := by simpa using h.mono (i:=1) (j:=5)
    linarith only [h.mono (i:=5) (j:=10),hl,h.size]
  change |Offset.value w K^2*Balsa.row w ζ K-Z (arc e u.1) u.2^2*Balsa.finite (arc e u.1) u.2| ≤ _
  rw [show ∀ a b c d : ℝ, a*b-c*d = a*(b-d)+(a-c)*d from fun _ _ _ _ => by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul hp hh (abs_nonneg _) zero_le_one)
    (mul_le_mul (Gauge.cell_pair h).square hm (abs_nonneg _) (by positivity))).trans ?_
  rw [one_mul,show x^29*(1/x^5) = x^24 by field_simp]
  linarith only [h.mono (i:=15) (j:=24),h.drop (i:=10) (j:=15) (C:=2)]

theorem first (h : Scale x L (p^6) (1/p) w) (hz : ‖land ζ-Q‖ ≤ x^350) :
    |normAvg w (sample p w ζ) - 2*B₁| ≤ 8*(x^6*π) + deficit p LZ.first := by
  have he : Ribbon.total LZ.first = 2*B₁ := by
    unfold Ribbon.total onChart B₁ firstChart
    ring
  rw [←he]
  exact Cress.compare h (accurate p w hz) first_integrable

theorem error_zero : Tendsto (fun p => deficit p LZ.first) (𝓝[>] 0) (𝓝 0) :=
  Cress.zero first_integrable

end Cress
end Moat
