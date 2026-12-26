module

public import Moat.Receiver
public import Moat.RelayCommon

/-! # Private packet modes, area, orthogonality and support above a radial cutoff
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

def port (r : ℝ) (i : I) (p : K → Site L → ℝ) (y : Site L) (k : K) :=
  privateMode r i (packet (p k) y)

def inside (δ : ℝ) (p : K → Site L → ℝ) :=
  ∀ k v, δ ≤ height v → p k v = 0

def avoids (δ r : ℝ) (F : K → Space I (Site L) → ℂ) :=
  ∀ x, δ ≤ height x → ∀ k, overlap (Relay.axis I r x) (F k) = 0

omit [Nonempty I] [Fintype K] in
theorem port_hidden (r : ℝ) (i : I) (p : K → Site L → ℝ) (y : Site L) (k : K) :
    hidden r (port r i p y k) := conceal _ _ _

omit [Fintype K] in
theorem inside.avoids (hp : inside δ p) (hr : 1 < r) (i : I) (y : Site L) :
    Receiver.avoids δ r (port r i p y) :=
  fun x hx k => Relay.packet_zero hr i (p k) y x (hp k x hx)

omit [Nonempty I] [Fintype K] [Fintype J] in
theorem separate (h : i ≠ j) (r : ℝ) (p : K → Site L → ℝ) (q : J → Site L → ℝ)
    (y : Site L) : Valve.Apart (port r i p y) (port r j q y) :=
  fun _ _ => Mirror.separate h _ _ _

omit [Fintype K] in
theorem port_weight (hr : 1 < r) (i : I) (p : K → Site L → ℝ) (y : Site L) (k : K) :
    weight (port r i p y k) ≤ fee I r * (area (p k) / volume L) := by
  rw [port,private_weight hr]
  exact mul_le_mul_of_nonneg_left (packet_weight _ _) (fee_pos I hr).le

theorem trace (hr : 1 < r) (i : I) (hp : ∑ k, area (p k) ≤ b*volume L) (y : Site L) :
    ∑ k, weight (port r i p y k) ≤ fee I r * b := by
  refine (sum_le_sum (fun k _ => port_weight hr i p y k)).trans ?_
  rw [←mul_sum,←sum_div]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (volume_pos L)).mpr hp) (fee_pos I hr).le

omit [Nonempty I] [Fintype K] in
theorem part (hq : Relay.common B Q) (r : ℝ) (i : I) (y : Site L) (k : K) :
    Included (port r i (B k) y) (port r i Q y) :=
  fun v => hq.bound k (fun f => ‖lower (privateMode r i (packet f y)) v‖^2)
    (fun _ => sq_nonneg _)

omit [Nonempty I] [Fintype K] [Fintype J] in
theorem avoids.join {F : K → Space I (Site L) → ℂ} {G : J → Space I (Site L) → ℂ}
    (hf : avoids δ r F) (hg : avoids δ r G) : avoids δ r (Guard.join F G) := by
  rintro x hx (k|j)
  · exact hf x hx k
  exact hg x hx j

omit [Nonempty I] [Fintype K] in
theorem avoids.scale {F : K → Space I (Site L) → ℂ}
    (hf : avoids δ r F) (s : ℝ) : avoids δ r (scaled s F) := by
  intro x hx k
  apply Record.orth_rev
  rw [scaled,overlap_scale,Record.orth_rev (hf x hx k),mul_zero]

end Receiver
end Moat
