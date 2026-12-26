module

public import Moat.ReceiverLine

/-! # A private seed on the lattice and explicit bounds in the dilute regime
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Receiver
open Moat.Dual Moat.LocalTest Moat.Guard Moat.Mirror
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {X I K H : Type} [Fintype X] [Fintype I] [Fintype K] [Fintype H]
    {a b c d t r s : ℝ}
open Moat.Chords Moat.Spectral
variable [Nonempty I] {δ D : ℝ} {i j : I} {k y : Site L}
    {f : Site L → ℝ} {p : K → Site L → ℝ} {q : J → Site L → ℝ}
    {B : K → H → Site L → ℝ} {Q : J → Site L → ℝ}
variable {E : Type} [Fintype E]
    {e : E → Site L → ℝ} {o : I} {U : Mirror.Test I L}
variable {l : I} {x z : ℝ}
open Moat.Ascent

def start (r : ℝ) (l : I) (f : Site L → ℝ) (ht : 0 < t) (y : Site L) :=
  Record.seed (privateMode r l (packet f y)) ht

omit [Nonempty I] in
theorem idle_start (r : ℝ) (l : I) (f : Site L → ℝ) (ht : 0 < t) (y : Site L) :
    idle r (start r l f ht y) :=
  (conceal r l (packet f y)).seed ht

theorem high_start (hr : 1 < r) (l : I) (ht : 0 < t) (hf : ∀ q, δ ≤ height q → f q = 0)
    (y : Site L) : Relay.restricted δ r (start r l f ht y) :=
  fun q hq => Record.seed_free ht (Relay.packet_zero hr l f y q (hf q hq))

theorem seed_bound (hr : 1 < r) (l : I) (ht : 0 < t)
    (hf : fee I r * (area f/volume L) ≤ t)
    (y : Site L) (v : Wave (Space I (Site L))) :
    ‖start r l f ht y v‖^2 ≤ 1*‖v‖^2 := by
  rw [one_mul]
  apply Record.seed_bound _ ht
  rw [private_weight hr]
  exact (mul_le_mul_of_nonneg_left (packet_weight _ _) (fee_pos I hr).le).trans hf

def factor (I : Type) [Fintype I] (r b : ℝ) := 1+fee I r*b

theorem factor_pos (I : Type) [Fintype I] [Nonempty I] (hr : 1 < r) (hb : 0 ≤ b) :
    0 < factor I r b := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (fee_pos I hr).le hb)

theorem fixed (d : Zone x z) (hr : 1 < r) (hb : 0 ≤ b) (hq : Relay.common B Q)
    (hB : ∀ k, ∑ u, area (B k u) ≤ b*Ascent.width x z*volume L)
    (i o j l : I) (p : K → Site L → ℝ) (e : E → Site L → ℝ)
    (ht : 0 < t) (hf : fee I r * (area f/volume L) ≤ t)
    (hx : 0 < x^4) (y : Site L) (v : Wave (Space I (Site L))) :
    ∑ u, ‖Relay.privateList r j B
      (row r i o j (x*z) p e Q hx (start r l f ht)) y u v‖^2 ≤
      factor I r b/(x^2*z^2)*‖v‖^2 := by
  have hx' := d.pos
  have hz := d.zpos
  have hv := list_bound hx hr (by positivity : 0 < x*z) (mul_nonneg hb d.width_pos.le) hq hB
    (seed_bound hr l ht hf) i o j p e y v
  refine hv.trans_eq ?_
  rw [factor,Ascent.width]
  field_simp

end Receiver
end Moat
