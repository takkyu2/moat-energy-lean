module

public import Moat.LoomDensity
public import Moat.LoomRadius
public import Moat.OffsetExchange

/-! # Variable arc probabilities and their reflected laws on the displaced lattice
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Loom
open Moat.Chords Moat.Tiles Moat.Offset Moat.Ribbon
variable {L : ℕ} [NeZero L] {j i k p q : Site L} {x w α B b Z s t r : ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
variable {f : Site L → ℝ} {A : Duet.Kernel L}
set_option exponentiation.threshold 5000

structure Space (L : ℕ) [NeZero L] (w b Z : ℝ) : Prop where
  factor : LogShell.Constants b Z 256
  box : 4 ∣ L
  width : 0 < w
  thin : Z^3*w ≤ 1
  fine : 2*Atlas.step L*Z ≤ w
  grid : 1 ≤ w*L

theorem space (h : Scale x L α B w) (hL : 4 ∣ L) (c : LogShell.Constants b Z 256)
    (hz : Z ≤ 1/x) : Space L w b Z := by
  have hx := h.pos
  have hx' := h.width
  have hc := c.pos
  refine ⟨c,hL,h.width,?_,?_,enough h⟩
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hz 3) hx'.le).trans ?_
    rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity),mul_one]
    exact h.high.trans h.mono
  refine (mul_le_mul_of_nonneg_left hz (by have := Atlas.step_pos L; positivity)).trans ?_
  rw [←mul_div_assoc,mul_one,div_le_iff₀ hx,mul_comm w]
  have h₁ : x^36 ≤ x := by simpa using h.mono (i:=1) (j:=36)
  linarith only [h.narrow,mul_le_mul_of_nonneg_right h₁ hx'.le,Atlas.step_pos L]

def width (w Z : ℝ) (j : Site L) := min (radius w j) (1/Z^3)
def fan (w b Z : ℝ) (j : Site L) : Site L → ℝ := arcLaw b Z (Loom.width w Z j)
def back (w b Z : ℝ) (j p : Site L) := fan w b Z j (other p j)

theorem fan_nonneg (w b Z : ℝ) (j p : Site L) : 0 ≤ fan w b Z j p := arc_pos ..

theorem fan_support (hp : fan w b Z j p ≠ 0) :
    Scatter.Low (Tube.margin b) (Z*Loom.width w Z j) p := arc_low hp

variable (s₀ : Space L w b Z)
include s₀

theorem Space.short : w ≤ 1 := by
  have h₁ := s₀.factor.one
  exact (le_mul_of_one_le_left s₀.width.le (one_le_pow₀ h₁)).trans s₀.thin

theorem Space.large (j : Site L) : radius w j ≤ Z := by
  have he := land_mem j
  have hh : ‖land j‖ ≤ π := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (abs_le.mpr he.1) (abs_le.mpr he.2)
  rw [radius]
  linarith only [hh,s₀.short,pi_lt_four,s₀.factor.big]

theorem Space.low (j : Site L) : w ≤ Loom.width w Z j :=
  le_min (radius_min _ _) ((le_div_iff₀ (pow_pos s₀.factor.pos _)).mpr
    ((mul_comm ..).trans_le s₀.thin))

theorem Space.high (j : Site L) : Z^3*Loom.width w Z j ≤ 1 := by
  rw [mul_comm]
  exact (le_div_iff₀ (pow_pos s₀.factor.pos _)).mp (min_le_right ..)

theorem Space.total (j : Site L) : ∑ p, fan w b Z j p = 1 :=
  arc_total s₀.factor s₀.box (s₀.width.trans_le (s₀.low j)) (s₀.fine.trans (s₀.low j)) (s₀.high j)

theorem Space.cap (j p : Site L) : fan w b Z j p ≤ Z^6/𝑽/(length w j)^2 := by
  have hz := s₀.factor.pos
  have hw := s₀.width.trans_le (s₀.low j)
  have hr := radius_pos s₀.width j
  have hv := volume_pos L
  have hh : radius w j / Z^4 ≤ Loom.width w Z j := by
    refine le_min (div_le_self hr.le (one_le_pow₀ s₀.factor.one)) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right (s₀.large j) (by positivity : 0 ≤ Z^3)).trans_eq (by ring)
  refine (arc_cap s₀.factor s₀.box hw (s₀.fine.trans (s₀.low j)) (s₀.high j) p).trans ?_
  rw [length_sq s₀.width]
  exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ Z^2/𝑽)
    (by positivity) hh).trans_eq (by field_simp)

theorem Space.forward : Law (length w) (Z^6/𝑽) (fan (L:=L) w b Z) :=
  ⟨div_nonneg (by positivity) (volume_pos L).le,fan_nonneg _ _ _,
    fun j => (s₀.total j).le,s₀.cap⟩

theorem Space.backward : Law (length w) (Z^6/𝑽) (back (L:=L) w b Z) := by
  refine ⟨s₀.forward.pos,fun _ _ => fan_nonneg ..,fun j => ?_,fun j p => s₀.cap j _⟩
  unfold back
  simp_rw [show ∀ p, other p j = other j p from fun p => by rw [other,other,add_comm]]
  rw [other_sum,s₀.total]

end Loom
end Moat
