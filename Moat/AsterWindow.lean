module

public import Moat.AsterAxis

/-! # A normal-coordinate cutoff for all four tips and its response at a small displacement
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aster
open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.Axial Moat.Pane
variable {L N : ℕ} [NeZero L] {k z l q u v : Site L} {i j : ZMod L} {o : Bool}
    {e b θ t x y w a d r h D R : ℝ} {Z : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑲" => Site L
local notation "𝑱" => Axial.Label L
local notation "𝑽" => volume L
set_option maxHeartbeats 700000
set_option exponentiation.threshold 6000

def mask (b θ : ℝ) (o : Bool) (k : 𝑲) :=
  cap θ (1/4) o k * shade b (c (turn o k).1)

def gain (b : ℝ) (o : Bool) (z : 𝑲) := shade b (s (turn o z).1)

def window (Z : Finset 𝑲) (b θ : ℝ) (o : Bool) :=
  Axial.list Z (mask b θ o)

theorem mask_unit (b θ : ℝ) (o : Bool) : UnitMask (mask (L:=L) b θ o) :=
  EdgeMask.unit_mul (cap_unit θ (1/4) o) fun _ => shade_range ..

omit [NeZero L] in
theorem gain_unit (b : ℝ) (o : Bool) : UnitMask (gain (L:=L) b o) :=
  fun _ => shade_range ..

theorem window_sq (hr : Frame r Z) (b θ : ℝ) (o : Bool) (k : 𝑲) :
    ∑ j, window Z b θ o j k ^ 2 ≤ 1 := by
  rw [window,list_sq hr]
  exact (Screen.unit_sq (mask_unit _ _ _ _).1 (mask_unit _ _ _ _).2).trans
    (mask_unit _ _ _ _).2

theorem active (hb : 0 < b) (hθ : 0 < θ) (h : mask b θ o k ≠ 0) :
    |c (turn o k).1| ≤ 2*b ∧ jac o k ≤ 2*θ ∧
    |c (turn o k).2-1| ≤ 8*θ^2 ∧ height k ≤ 2*b + 8*θ^2 := by
  have hc := cap_live hθ (left_ne_zero_of_mul h)
  have hm : |c (turn o k).1| ≤ 2*b :=
    le_of_not_gt fun hh => right_ne_zero_of_mul h (shade_off hb hh.le)
  have he : |c (turn o k).1+c (turn o k).2-1| ≤ 1/4 :=
    (turn_height o k).trans_le hc.1
  have ha : -(1/2) ≤ c (turn o k).2 := by
    linarith only [abs_le.mp he,abs_le.mp (c_range (turn o k).1)]
  have hu := (abs_le.mp (c_range (turn o k).2)).2
  have hh : |c (turn o k).2-1| ≤ 8*θ^2 := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hc.2 2
    rw [jac,sq_abs] at h₁
    rw [abs_le]
    constructor <;> linarith only [h₁,cs (turn o k).2,hu,sq_nonneg θ,
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ha)]
  refine ⟨hm,hc.2,hh,?_⟩
  rw [←turn_height o k]
  change |c (turn o k).1+c (turn o k).2-1| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hm,abs_le.mp hh]

theorem gain_step (hb : 0 < b) (hl : axis e o l) (z : 𝑲) :
    |shade b (c (turn o (l+z)).1) - gain b o z| ≤ 100*e^2/b := by
  have hh := shade_step hb |c ((turn o l).1+(turn o z).1)| |s (turn o z).1|
  rw [gain,turn_add,Prod.fst_add]
  have he (u : ℝ) : shade b |u| = shade b u := by rw [shade,shade,abs_abs]
  rw [he,he] at hh
  exact hh.trans (div_le_div_of_nonneg_right
    ((normal_step hl.1 _).trans (by linarith)) hb.le)

theorem shifted (hb : 0 < b) (hθ : 0 < θ) (hθ' : θ ≤ 1/8)
    (he : 0 ≤ e) (he' : 40*e ≤ θ) (hd : d ≤ e^2)
    (hl : l ∈ edges L (16*e^2) d) (ht : l ∈ shell L t)
    (hz : gap z 0 ≤ θ/8) (o : Bool) :
    |mask b θ o (l+z) - gain b o z * cap θ t o l| ≤ 100*e^2/b := by
  have hg := step l z
  have h₁ : e ≤ 1/100 := by linarith
  have h₂ : e^2 ≤ 1/10000 := by nlinarith only [he,h₁]
  have h₃ : height l ≤ d := mem_shell.mp (edges_subset _ _ _ hl)
  have hs : l+z ∈ shell L (1/4) :=
    mem_shell.mpr ((change_g _ l).trans (by linarith only [hg,h₃,h₂,hd,hθ',hz]))
  rw [mask,Axial.cap,Spectral.cut,ite_eq_left hs,Axial.cap,Spectral.cut,ite_eq_left ht]
  rcases dichotomy hd hl o with ha|ha
  · have hj : jac o l ≤ 10*e := tangent he ha.2
    rw [EdgeMask.tip_core hθ (show jac o (l+z) ≤ θ by
      linarith only [(perturb o l (l+z)).1,hj,hg,hz,he',hθ]),
      EdgeMask.tip_core hθ (show jac o l ≤ θ by linarith),one_mul,mul_one]
    exact gain_step hb ha _
  have hj := axis_jac ha
  rw [EdgeMask.tip_off hθ (show 2*θ ≤ jac o (l+z) by
    have H := (perturb o (l+z) l).1
    rw [gap_comm] at H
    linarith only [H,hj,hg,hz,hθ',h₂]),
    EdgeMask.tip_off hθ (show 2*θ ≤ jac o l by linarith),zero_mul,mul_zero,sub_zero,abs_zero]
  positivity

end Aster
end Moat
