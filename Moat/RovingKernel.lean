module

public import Moat.RovingBound
public import Moat.ConduitFar

/-! # An extra factor for paying the spatial shift after modulation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Roving
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ascent Moat.Pane
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Cloud Moat.Axial Moat.Receiver Moat.Mirror
variable {x z H δ w m β u c b : ℝ} {N : ℕ} {ψ : Wave (Site L)} {Z : Finset (Site L)}
    {Q : Bool → J → Site L → ℝ} {e : Bool → Site L → ℝ}
    {θ : ℝ} {I : Type} [Fintype I] [Nonempty I] {i₀ i₁ i₂ i₃ : I}
open Moat.Dual Moat.LocalTest
variable {y : Site L} {o : Bool} {K : Type} [Fintype K]
    {V : Site L → Bool × K → Op I (Site L)} {P : Bool → K → Site L → ℝ}
    {E : Type} [Fintype E] {F : Bool × K → Site L → ℝ}
    {g : Site L → ℝ} {a s : ℝ}
open Moat.Aperture Moat.Across
variable {y₀ y₁ : Site L} {Y W : Finset (Site L)} {f : Site L → ℝ}
    {F₀ : K → Site L → ℝ} {R D : ℝ}
def pad (Z W : Finset (Site L)) (r : ℝ) :=
  soften Z (Screen.χ W (8*r)) 4

theorem plateau (h : Frame r Z) (hw : Admissible (8*r) W) (k : Site L)
    (hk : gap k 0 ≤ 2*(4*r)) : pad Z W r k = 1 := by
  have he (j : ℕ) (k : Site L) (hh : gap k 0 + 2*j*r ≤ 16*r) :
      soften Z (Screen.χ W (8*r)) j k = 1 := by
    induction j generalizing k with
    | zero => exact hw.values.2.1 _ (by push_cast at hh;linarith)
    | succ j ih =>
      rw [soften,Cloud.avg,div_eq_iff h.pos.ne',one_mul]
      conv => rhs;rw [←mul_one (Z.card:ℝ),←nsmul_eq_mul,←sum_const]
      apply sum_congr rfl
      intro z hz
      apply ih
      push_cast at hh
      linarith only [hh,gap_tri (k-z) k 0,gap_back k z,(mem_filter.mp (h.admissible.2.2.1 hz)).2]
  exact he 4 k (by push_cast;linarith)

def multiplier (Z : Finset (Site L)) (j x y : Site L) :=
  phase j x*conj (phase j y)*brick Z x y ^ 4

theorem modulus (Z : Finset (Site L)) (j x y : Site L) :
    ‖multiplier Z j x y‖ = ‖brick Z x y‖^4 := by
  simp [multiplier]

theorem packet_shift (f : Site L → ℝ) (j x y : Site L) :
    packet (fun k => f (k-j)) x y = phase j x*conj (phase j y)*packet f x y := by
  unfold packet
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight j) _ _ fun k => ?_
  rw [Equiv.subRight_apply,Axial.modulation x j k,Axial.modulation y j k,map_mul]
  ring

theorem kernel_eq (hw : Admissible (8*r) W) (Z : Finset (Site L)) (j x y : Site L) :
    packet (fun k => pad Z W r (k-j)) x y =
      (Cloud.K W (thick L (8*r)) x y:ℂ) * multiplier Z j x y := by
  rw [packet_shift,pad,soften_packet,Screen.χ,thick,K_real hw.1 (disk_reflects _ _),multiplier]
  ring

theorem kernel_zero (hw : Admissible (8*r) W) (Z : Finset (Site L)) (x y : Site L) :
    packet (pad Z W r) x y =
      (Cloud.K W (thick L (8*r)) x y:ℂ) * brick Z x y ^ 4 := by
  rw [pad,soften_packet,Screen.χ,thick,K_real hw.1 (disk_reflects _ _),mul_comm]

end Roving
end Moat
