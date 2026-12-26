module

public import Moat.ReceiverModes

/-! # An explicit low record with auxiliary and outgoing modes in the denominator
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

def extra (r : ℝ) (o j : I) (s : ℝ) (e : E → Site L → ℝ)
    (Q : J → Site L → ℝ) (y : Site L) :=
  join (port r o e y) (scaled s (port r j Q y))

def row (r : ℝ) (i o j : I) (s : ℝ) (p : K → Site L → ℝ)
    (e : E → Site L → ℝ) (Q : J → Site L → ℝ) (ha : 0 < a)
    (U : Mirror.Test I L) (y : Site L) (k : K) :=
  arm (port r i p y) (extra r o j s e Q y) ha k ∘ₗ U y

variable (p e Q) (i o j) (s) (ha : 0 < a) (U)
omit [Nonempty I] in
theorem idle_row (hu : ∀ y, idle r (U y)) (y : Site L) (k : K) :
    idle r (row r i o j s p e Q ha U y k) := by
  apply idle.comp _ (hu y)
  refine (idle_low _ _).comp (idle_resolve ?_ ha)
  rintro (l|l|l)
  · exact port_hidden _ _ _ _ _
  · exact port_hidden _ _ _ _ _
  exact (port_hidden _ _ _ _ _).scale _

theorem restricted_row (hr : 1 < r)
    (hp : inside δ p) (he : inside δ e) (hq : inside δ Q)
    (hu : ∀ y, Relay.restricted δ r (U y)) (y : Site L) (k : K) :
    Relay.restricted δ r (row r i o j s p e Q ha U y k) := by
  have hh := (hp.avoids hr i y).join ((he.avoids hr o y).join ((hq.avoids hr j y).scale s))
  intro x hx v
  simp only [row,arm,extra,LinearMap.comp_apply]
  rw [lower_comm (Relay.axis I r x),resolve_comm _ _ ha (hh x hx),hu y x hx v]

omit [Nonempty I] in
theorem row_bound (hu : ∀ y v, ‖U y v‖^2 ≤ D*‖v‖^2)
    (y : Site L) (v : Wave (Space I (Site L))) :
    ∑ k, ‖row r i o j s p e Q ha U y k v‖^2 ≤ D/a*‖v‖^2 := by
  exact (limited _ _ ha (U y v)).trans
    ((mul_le_mul_of_nonneg_left (hu y v) (by positivity)).trans_eq (by ring))

variable {p e Q i o j s U}

omit [Nonempty I] [Fintype K] [Fintype H] in
theorem idle_list {V : Site L → K → Op I (Site L)} (hv : ∀ y k, idle r (V y k))
    (j : I) (B : K → H → Site L → ℝ) (y : Site L) (u : K × H) :
    idle r (Relay.privateList r j B V y u) :=
  (conceal r j _).raise.comp (hv y u.1)

theorem list_bound (hr : 1 < r) (hs : 0 < s) (hb : 0 ≤ b) (hq : Relay.common B Q)
    (ht : ∀ k, ∑ l, area (B k l) ≤ b*volume L)
    (hu : ∀ y v, ‖U y v‖^2 ≤ D*‖v‖^2)
    (i o j : I) (p : K → Site L → ℝ) (e : E → Site L → ℝ)
    (y : Site L) (v : Wave (Space I (Site L))) :
    ∑ u, ‖Relay.privateList r j B (row r i o j s p e Q ha U) y u v‖^2 ≤
      ((1/s^2+fee I r*b/a)*D)*‖v‖^2 := by
  have hf := fee_pos I hr
  rw [Fintype.sum_prod_type,mul_assoc _ D]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu y v) (by positivity))
  exact created ha hs (mul_nonneg hf.le hb)
    (right (port r o e y) (scaled s (port r j Q y)))
    (fun k => part hq r j y k) (fun k => trace hr j (ht k) y) (port r i p y) (U y v)

end Receiver
end Moat
