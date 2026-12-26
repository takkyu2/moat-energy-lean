module

public import Moat.Contour
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Arc speed and the coarea measure of g=0
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

attribute [local instance 2000] SpecNumerals.two SpecNumerals.four SpecNumerals.five

namespace Contour

def sx (z : ℝ) := √(1 - (coord z)^2)
def sy (z : ℝ) := √(1 - z^4/4)

def dx (z : ℝ) := -(2*z^3) / sx z
def dy (z : ℝ) := 2*z / sy z

def tangent (e : Arc) (z : ℝ) := act e (dx z) (dy z)

def baseWeight (z : ℝ) := 2 / ((2*π)^2 * sx z * sy z)

def density (z : ℝ) := z * baseWeight z

variable {z : ℝ}

theorem sx_pos (hz : z ∈ Set.Icc (0:ℝ) 1) : 0 < sx z := by
  obtain ⟨hl,hu⟩ := coord_bound hz
  exact sqrt_pos.mpr (by nlinarith)

theorem sy_pos (hz : z ∈ Set.Icc (0:ℝ) 1) : 0 < sy z := by
  have h := pow_le_one₀ hz.1 hz.2 (n := 4)
  exact sqrt_pos.mpr (by linarith)

theorem base_pos (hz : z ∈ Set.Icc (0:ℝ) 1) : 0 < baseWeight z := by
  have h := sx_pos hz
  have h' := sy_pos hz
  unfold baseWeight
  positivity

theorem density_pos (hz : z ∈ Set.Ioo (0:ℝ) 1) : 0 < density z :=
  mul_pos hz.1 (base_pos (Set.Ioo_subset_Icc_self hz))

theorem continuous_sx : Continuous sx := by unfold sx coord; fun_prop
theorem continuous_sy : Continuous sy := by unfold sy; fun_prop

theorem continuous_base : ContinuousOn baseWeight (Set.Icc 0 1) := by
  have hc : Continuous (fun z => (2*π)^2 * sx z * sy z) :=
    (continuous_const.mul continuous_sx).mul continuous_sy
  exact continuousOn_const.div hc.continuousOn (fun z hz => by
    have := sx_pos hz; have := sy_pos hz; positivity)

theorem continuous_density : ContinuousOn density (Set.Icc 0 1) :=
  continuousOn_id.mul continuous_base

theorem sin_x (z : ℝ) : sin (xangle z) = sx z := sin_arccos _

theorem sqrt_y (z : ℝ) : √(1-(1-coord z)^2) = z^2 * sy z := by
  rw [show 1-(1-coord z)^2 = (z^2)^2 * (1 - z^4/4) by unfold coord; ring,
    sqrt_mul (sq_nonneg _),sqrt_sq (sq_nonneg _)]
  rfl

theorem sin_y (z : ℝ) : sin (yangle z) = z^2 * sy z := (sin_arccos _).trans (sqrt_y z)

theorem jacobian_y (e : Arc) (z : ℝ) :
    J (arc e z) = if e.1 then sx z else z^2 * sy z := by
  have hx : 0 ≤ sx z := sqrt_nonneg _
  have hy : 0 ≤ sy z := sqrt_nonneg _
  unfold J arc act
  split <;> simp [sin_sign,abs_mul,sin_x,sin_y,abs_of_nonneg hx,abs_of_nonneg hy]

theorem coord_deriv (z : ℝ) : HasDerivAt coord (2*z^3) z := by
  have h := ((hasDerivAt_id' z).pow 4).div_const 2
  convert h using 1
  · rfl
  norm_num
  ring

theorem x_deriv (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt xangle (dx z) z := by
  have ⟨hl,hu⟩ := coord_inside hz
  have hh := (hasDerivAt_arccos (x := coord z) (by linarith) (by linarith)).comp z (coord_deriv z)
  convert hh using 1
  · rfl
  unfold dx sx
  ring

theorem y_deriv (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt yangle (dy z) z := by
  have ⟨hl,hu⟩ := coord_inside hz
  have hh := (hasDerivAt_arccos (x := 1-coord z) (by linarith) (by linarith)).comp z
    ((coord_deriv z).const_sub 1)
  convert hh using 1
  · rfl
  have h := sy_pos (Set.Ioo_subset_Icc_self hz)
  have hz' := hz.1
  rw [sqrt_y,dy]
  field_simp

theorem tangent_deriv (e : Arc) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => (arc e t).1) (tangent e z).1 z ∧
    HasDerivAt (fun t => (arc e t).2) (tangent e z).2 z := by
  rcases e with ⟨b,s,t⟩
  cases b
  · exact ⟨(x_deriv hz).const_mul _,(y_deriv hz).const_mul _⟩
  · exact ⟨(y_deriv hz).const_mul _,(x_deriv hz).const_mul _⟩

theorem grad_len (e : Arc) (z : ℝ) :
    length₂ (grad (arc e z)) = √(sx z ^ 2 + (z^2*sy z)^2) := by
  rcases e with ⟨b,s,t⟩
  cases b <;> simp [grad,arc,act,length₂,sin_x,sin_y,mul_pow,add_comm]

theorem tan_len (e : Arc) (z : ℝ) :
    length₂ (tangent e z) = √(dx z ^ 2 + dy z ^ 2) := by
  rcases e with ⟨b,s,t⟩
  cases b <;> simp [tangent,act,length₂,mul_pow,add_comm]

theorem grad_pos (e : Arc) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    0 < length₂ (grad (arc e z)) := by
  rw [grad_len]
  have hx := sx_pos hz
  positivity

theorem grad_nonzero {p : Momentum} (hp : p ∈ curve) : 0 < length₂ (grad p) := by
  obtain ⟨e,z,hz,rfl⟩ := cover hp
  exact grad_pos e hz

/-- dω = ds/((2π)^2 |∇g|), with ds computed from the actual tangent. -/
theorem coarea (e : Arc) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    density z = length₂ (tangent e z) / ((2*π)^2 * length₂ (grad (arc e z))) := by
  have hx := sx_pos hz
  have hy := sy_pos hz
  have hz₀ := hz.1
  have hp := grad_pos e hz
  rw [eq_div_iff (by positivity),grad_len,tan_len,density,baseWeight]
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow,mul_pow ((2*π)^2),sq_sqrt (by positivity),sq_sqrt (by positivity),dx,dy]
  field_simp
  ring

end Contour
end Moat
