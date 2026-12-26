module

public import Moat.ReceiverScore

/-! # The seeded record satisfies both tests without operator-side hypotheses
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
variable {A C Y P R α η β γ ε ρ : ℝ}
    {u : Bool → K → Site L → ℝ} {w : Bool → H → Site L → ℝ}
    {W : Site L → Bool × K × H → ℝ}
    {T : Site L → (Bool × K) × H → Op I (Site L)}
    {F : Bool → H → Site L → ℝ} {V : Site L → Bool × K → Op I (Site L)}
open Moat.Patchwork
variable {ψ : Wave (Site L)} {N : ℕ}
variable {p₀ : Bool × K → Site L → ℝ} {g D₁ D₂ : ℝ}

def bank (r x z : ℝ) (i o j l : I)
    (p₀ : Bool × K → Site L → ℝ) (e : E → Site L → ℝ)
    (F : Bool → H → Site L → ℝ) (f : Site L → ℝ) (hx : 0 < x^4) (hg : 0 < g) :=
  row r i o j (x*z) p₀ e (bothAxes F) hx (start r l f hg)

theorem conform (s₀ : Zone x z) (hr : 1 < r) (hb : 0 ≤ b)
    (hC : 1 ≤ C) (hC' : factor I r b ≤ C)
    (i o j l : I) (hx : 0 < x^4) (hg : 0 < g)
    (hp : inside δ p₀) (he : inside δ e) (hq : ∀ o, inside δ (F o))
    (hf : ∀ k, δ ≤ height k → f k = 0)
    (hF : ∀ o, ∑ j, area (F o j) ≤ b*Ascent.width x z*volume L)
    (ht : fee I r * (area f/volume L) ≤ g) :
    let V := bank r x z i o j l p₀ e F f hx hg
    let T := Relay.privateList r j (byAxis K F) V
    (∀ y k, idle r (V y k)) ∧ (∀ y k, Relay.restricted δ r (V y k)) ∧
    (∀ y v, ∑ k, ‖V y k v‖^2 ≤ C/x^4*‖v‖^2) ∧
    (∀ y u, idle r (flat T y u)) ∧
    (∀ y v, ∑ u, ‖flat T y u v‖^2 ≤ factor I r b/(x^2*z^2)*‖v‖^2) ∧
    (∀ y v, ∑ u, ‖T y u v‖^2 ≤ C*z^10/x^2*‖v‖^2) := by
  have hQ : inside δ (bothAxes F) := fun k => hq k.1 k.2
  have hu := idle_start r l f hg
  have hv := seed_bound hr l hg ht
  have hi := idle_row (i:=i) (o:=o) (j:=j) (s:=x*z) (p:=p₀) (e:=e)
    (Q:=bothAxes F) (ha:=hx) (U:=start r l f hg) hu
  have hV := row_bound (r:=r) (i:=i) (o:=o) (j:=j) (s:=x*z) (p:=p₀) (e:=e)
    (Q:=bothAxes F) (ha:=hx) (U:=start r l f hg) hv
  have hu' := high_start hr l hg hf
  have hδ := restricted_row (i:=i) (o:=o) (j:=j) (s:=x*z) (ha:=hx)
    (p:=p₀) (e:=e) (Q:=bothAxes F) (U:=start r l f hg) hr hp he hQ hu'
  have hT := fixed s₀ hr hb (by_common K F) (fun k => hF k.1) i o j l p₀ e hg ht hx
  refine ⟨hi,hδ,fun y v => (hV y v).trans ?_,fun y _ => idle_list hi j (byAxis K F) y _,
    fun y v => ?_,fun y v => (hT y v).trans ?_⟩
  · gcongr
  · rw [flat_sum]
    exact hT _ _
  have hx' := s₀.pos
  have hz := s₀.zpos
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have ht' := hC'.trans (le_mul_of_one_le_right (zero_le_one.trans hC) (one_le_pow₀ (n:=12) s₀.one))
  linarith only [mul_le_mul_of_nonneg_right ht' (sq_nonneg x)]

end Receiver
end Moat
