module

public import Moat.ShearPair
public import Moat.AscentMesh

/-! # Preservation of the logarithmic coefficient at the cutoff used by the high channel
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Shear
open Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L}
    {x y a b c d t e δ u v : ℝ}

open Moat.Chords
variable {k q l p z : Site L} {r h α β η : ℝ}

variable {B H T : ℝ}

open Moat.Trio

open Ascent
variable {w C : ℝ}


theorem inner_pos (s : Zone x w) : 0 < Ascent.inner x w := by
  have := s.zpos
  have := s.pos
  unfold Ascent.inner
  positivity

theorem log_inner (s : Zone x w) (hw : 11 ≤ w) :
    2 * log (11/Ascent.inner x w) ≤ w^4 := by
  have hx := s.pos
  have hz := s.zpos
  have he : 11 / Ascent.inner x w ≤ 1/x^2 := by
    rw [Ascent.inner]
    field_simp
    exact hw.trans (le_self_pow₀ s.one (by decide))
  have hp := log_le_log (by unfold Ascent.inner;positivity) he
  rw [s.value,ell,one_div,log_inv,log_pow]
  rw [one_div,log_inv,log_pow] at hp
  push_cast at *
  linarith only [hp]

theorem choose (hC : 1 < C) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ factor e < C := by
  have ht : Tendsto factor (𝓝[>] 0) (𝓝 1) := by
    have hh : Continuous factor := by unfold factor; fun_prop
    have he : factor 0 = 1 := by norm_num [factor]
    exact he ▸ hh.continuousAt.continuousWithinAt (x:=0)
  suffices ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e ≤ 1 ∧ factor e < C from this.exists
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds,
    ht.eventually (gt_mem_nhds hC)] with e h₁ h₂ h₃
  exact ⟨h₁,h₂.le,h₃⟩

theorem leading (s : Zone x w) (hw : 11 ≤ w) (he : 0 ≤ e)
    (hr : 0 < r) (hr' : r ≤ 1) (hc : factor e < C)
    (h : 2*π*(1/T^2) ≤ (C-factor e)*w) :
    factor e * log (11/Ascent.inner x w) / (π*r) + 1/T^2 ≤ C*w^4 / (2*π*r) := by
  have ht : 0 ≤ factor e := by unfold factor;positivity
  have hd := h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ s.one (by decide : 4 ≠ 0))
    (sub_nonneg.mpr hc.le))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*π*r)
  rw [div_mul_cancel₀ _ (by positivity),add_mul,
    show 2*π*r=2*(π*r) by ring,mul_left_comm _ (2:ℝ),div_mul_cancel₀ _ (by positivity)]
  linarith only [hd,mul_le_mul_of_nonneg_left (log_inner s hw) ht,
    mul_le_of_le_one_right (by positivity : 0 ≤ 2*π*(1/T^2)) hr']

end Shear
end Moat
