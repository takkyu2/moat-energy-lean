module

public import Moat.FlaxModel

/-! # Isolation of a single axis at each occupied total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Flax
open Moat.Chords Moat.Shear Moat.Spectral Moat.Loam Moat.Wren
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v P ζ k l : Site L} {o : Bool} {p w n e r t a b ε θ H : ℝ}
    {U : Site L → Site L → E} {Y : Bool → Site L → E}
local notation "𝑉" => volume L
local notation "𝑶" => Loam.cut p w
local notation "𝑍" => (fun v => Lagoon.combine (fun o => target w o v) Y)
local notation "𝑴" => (∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)
local notation "𝑹" => model p w n Y
local notation "𝑯" => (w/n*𝑉)

open Moat.Quill
variable {z : Size} {i : Bool} {α δ σ D : ℝ}
local notation "𝜂" => z.gapLimit
local notation "𝑱" => Compass.jacobian z.α 𝜂 z.σ
local notation "𝑻" => z.totalWidth

def Active (θ w : ℝ) (Y : Bool → Site L → E) :=
  ∀ o ζ, fourier (Y o) ζ ≠ 0 → height ζ ≤ w ∧ jac o ζ ≤ θ

theorem unique (hh : height k ≤ 1/4) (ho : jac o k ≤ 1/8) (hi : jac i k ≤ 1/8) :
    o = i := by
  have he (j : Bool) (hj : jac j k ≤ 1/8) : Axial.cap (1/8) (1/4) j k = 1 := by
    rw [Axial.cap,Spectral.cut,ite_eq_left (mem_shell.mpr hh),
      EdgeMask.tip_core (by norm_num) hj]
  have h := Axial.cap_disjoint (by norm_num : (0:ℝ) < 1/8) (by norm_num)
    (le_refl (1/4:ℝ)) k
  have h₁ := he o ho
  have h₂ := he i hi
  cases o <;> cases i <;> first | rfl | simp only [h₁,h₂,one_ne_zero,or_self] at h

theorem alone (hs : Active θ w Y) (hw : w ≤ 1/4) (ht : θ ≤ 1/8)
    (ho : fourier (Y o) ζ ≠ 0) (i : Bool) (hi : i ≠ o) : fourier (Y i) ζ = 0 := by
  by_contra h
  exact hi (unique ((hs i ζ h).1.trans hw) ((hs i ζ h).2.trans ht)
    ((hs o ζ ho).2.trans ht))

omit [NeZero L] in
theorem limits (s : Mesh L z) :
    𝜂 ≤ 1/10^8 ∧ 𝜂 ≤ z.α ∧ 𝑻 ≤ z.θ/8 ∧ z.σ ≤ z.θ/8 := by
  have ha := s.grid.angle
  have hb := s.angle
  have hu := mul_le_of_le_one_left ha.le s.unit
  have hα : 2*z.α > 0 := by positivity
  have hf : 8 ≤ Fringe.factor (2*z.α) := by
    unfold Fringe.factor
    have h : 7 ≤ 10^11/(2*z.α)^2 := (le_div_iff₀ (by positivity)).mpr
      (by linarith only [pow_le_one₀ hα.le hb (n:=2)])
    linarith only [h]
  have hu₀ : 0 ≤ 2*(8:ℕ)*z.u := mul_nonneg (by positivity) s.move.le
  have ht : 0 ≤ 𝑻 := add_nonneg s.low hu₀
  have hh := mul_le_mul_of_nonneg_right hf (add_nonneg ht s.narrow.le)
  have hc := s.close
  norm_num at hc hu₀
  refine ⟨?_,?_,?_,?_⟩
  · unfold Size.gapLimit;linarith only [hu,hb]
  · unfold Size.gapLimit;linarith only [hu,ha]
  · linarith only [hh,hc,s.tip,s.narrow,hu₀]
  linarith only [hh,hc,s.tip,ht,hu₀]

theorem pair (s : Mesh L z) (hB : z.B*z.w ≤ 𝑻) (hα : 8*z.α ≤ p^6)
    (hb : 1/p ≤ z.B) (hv : Loam.cut p z.w v)
    (hh : height (P+v) ≤ z.w) (ho : jac o (P+v) ≤ z.θ/64) :
    Compass.Pair z.α 𝜂 𝑻 o P (P+v) (-v) := by
  obtain ⟨h₁,_,h₂,_⟩ := limits s
  have ht := s.w_le.trans hB
  have h₃ := s.margin
  refine ⟨hh.trans ht,?_,?_,?_,?_,?_⟩
  · rw [Offset.height_neg]
    exact hv.1.2.trans ((mul_le_mul_of_nonneg_right hb s.width.le).trans hB)
  · rw [add_neg_cancel_right,gap_zero]
    exact s.width.le.trans ht
  · linarith only [ho,h₃,s.tip]
  · exact EdgeMask.axial_cos (d:=z.w) (by rw [turn_height];exact hh)
      (by change jac o (P+v) ≤ _;linarith only [ho,h₃,s.tip])
      (by linarith only [ht,h₂,h₃]) (by linarith only [h₁])
  rw [Sill.jac_neg]
  linarith only [hv.1.1 o,hα,s.grid.angle]

end Flax
end Moat
