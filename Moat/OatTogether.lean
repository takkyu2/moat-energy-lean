module

public import Moat.OatSupport
public import Moat.GinkgoResult

/-! # Two orthogonal endpoint orientations share the exact twelve-placement quartic bound
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Oat
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Spectral
variable {L : ℕ} [NeZero L] {k u v m P z l j K p q : Site L} {o : Bool}
    {C D w t r a b h θ δ τ x α B σ H R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Site L → E} {T : Site L → Site L → Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

open Moat.Fennel Moat.PairLog
variable {Q : Site L → Site L × Axial.Label L → E}
    {U : Site L → Site L → Site L → E} {p₀ : ℝ}
local notation "𝑺" => (edges L (16*e^2) d)
local notation "𝜶" => (1/(2*C))
local notation "𝑩" => (R*w)
local notation "𝑻" => (16*(R*w))
local notation "𝑷" => (Aster.window Z (R*w) θ o)
local notation "𝓞" => (Fennel.output a μ W F 𝑷 Q)

variable {G : Bool → Site L → Site L → Site L → E}
local notation "𝑮" => (∑ i, G i)

omit [NeZero L] [InnerProductSpace ℂ E] in
theorem select (hp : 𝑮 k u P ≠ 0) : ∃ i, G i k u P ≠ 0 := by
  by_contra! h
  exact hp (by simp [h])

omit [InnerProductSpace ℂ E] in
theorem disjoint (ht : t ≤ 1/4) (hj : θ ≤ 1/8)
    (hp : ∀ i, G i k u P ≠ 0 → AtTip t θ i k) :
    ‖𝑮 k u P‖^2 = ∑ i, ‖G i k u P‖^2 := by
  suffices G false k u P = 0 ∨ G true k u P = 0 by
    rcases this with hh|hh <;> simp [hh]
  by_contra! h
  have hx := hp false h.1
  have hy := hp true h.2
  exact Bool.false_ne_true (Flax.unique (hx.1.trans ht) (hx.2.trans hj) (hy.2.trans hj))

omit [InnerProductSpace ℂ E] in
theorem bill (ht : t ≤ 1/4) (hj : θ ≤ 1/8)
    (hp : ∀ i k u P, G i k u P ≠ 0 → AtTip t θ i k) (a σ : ℝ) :
    Ginkgo.bill a σ t 𝑮 = ∑ i, Ginkgo.bill a σ t (G i) := by
  have he (k u P : 𝑲) := disjoint ht hj (fun i => hp i k u P)
  simp only [Ginkgo.bill,he]
  simp only [mul_sum,Fintype.sum_bool,mul_add,sum_add_distrib]

def zone (t θ : ℝ) (k : 𝑲) :=
  if height k ≤ t ∧ ∃ i, jac i k ≤ θ then (1 : ℝ) else 0

def layer (t : ℝ) (k : 𝑲) := if height k ≤ t then (1 : ℝ) else 0

theorem together (ha : 0 ≤ a) (hσ : 0 < σ) (ht : 0 < t)
    (ht' : t ≤ 1/4) (hj : θ ≤ 1/8) (hα : θ < α)
    (hp : ∀ i k u P, G i k u P ≠ 0 → Place α t θ i k u P) :
    Ginkgo.weightedSum a σ (Ginkgo.send (fun _ _ => 1) 𝑮) ≤
      ∑ i, Ginkgo.bill a σ t (G i) := by
  rw [←bill ht' hj (fun i k u P h => (hp i k u P h).tip)]
  refine Ginkgo.result (f:=zone t θ) (g:=layer t) ht ha hσ (by simp)
    (fun k => by unfold zone;split <;> norm_num) (fun k => by unfold layer;split <;> norm_num)
    (fun k h => by simp [zone,layer,h.not_ge]) ?_
  intro k u P h
  obtain ⟨i,hi⟩ := select h
  have hh := hp i k u P hi
  exact ⟨ite_eq_left ⟨hh.tip.1,⟨i,hh.tip.2⟩⟩,ite_eq_left hh.far.1,
    ite_eq_right (fun h => by
      obtain ⟨j,hj'⟩ := h.2
      exact hα.not_ge ((hh.far.2 j).trans hj'))⟩

end Oat
end Moat
