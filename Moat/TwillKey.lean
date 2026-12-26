module

public import Moat.SideCells

/-! # A factored position weight on each discrete circle
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Twill

open Moat.Chords Moat.Side
variable {L : ℕ} [NeZero L] {x y z k p q : Site L} {a b t d u r : ℝ}

def key (t : ℝ) (v : ℂ) := 1 + (t:ℂ)*(1-v)

omit [NeZero L] in
theorem key_min (ht : 0 ≤ t) {v : ℂ} (hv : ‖v‖ = 1) : 1 ≤ ‖key t v‖ := by
  have h : ‖((1+t:ℝ):ℂ)‖ ≤ ‖key t v‖ + ‖(t:ℂ)*v‖ := by
    rw [show ((1+t:ℝ):ℂ) = key t v + (t:ℂ)*v by unfold key;push_cast;ring]
    exact norm_add_le ..
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,hv] at h
  linarith only [h]

omit [NeZero L] in
theorem key_grow (ht : 0 ≤ t) {v : ℂ} (hv : ‖v‖ = 1) :
    t*‖1-v‖ ≤ 2*‖key t v‖ := by
  have h := norm_sub_le (key t v) 1
  rw [show key t v - 1 = (t:ℂ)*(1-v) by unfold key;ring,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg ht,norm_one] at h
  linarith only [h,key_min ht hv]

theorem unit (x : ZMod L) : ‖ZMod.stdAddChar x‖ = 1 := by
  simp [ZMod.stdAddChar_apply]

def cost (d : ℝ) (x : ZMod L) := (‖key (1/d) (ZMod.stdAddChar x)‖^2)⁻¹

theorem cost_one (hd : 0 < d) (x : ZMod L) : cost d x ≤ 1 := by
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (key_min (by positivity) (unit x)))

theorem cost_decay (hd : 0 < d) (hu : 0 < u) {x : ZMod L}
    (h : u ≤ ‖1-ZMod.stdAddChar x‖) : cost d x ≤ (2*d/u)^2 := by
  have hc := key_min (by positivity : 0 ≤ 1/d) (unit x)
  have hh := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/d)).trans
    (key_grow (by positivity) (unit x))
  rw [cost,←inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  have hx := zero_lt_one.trans_le hc
  field_simp at hh ⊢
  linarith only [hh]

end Twill
end Moat
