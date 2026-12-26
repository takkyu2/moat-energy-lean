module

public import Moat.CottonResult

/-! # Linear superposition of the two physical recoil channels
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Hemp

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


variable {I : Type} [Fintype I]
    {A : Bool → Site L → Site L → Site L → Wave (Mirror.Space I (Site L))}
    {Y₀ : Bool → Site L → E}
local notation "𝑿" => Wave (Mirror.Space I (Site L))
local notation "𝓐" => (∑ i, A i)
local notation "𝓘" => (∑ i, Cumin.ideal w β i (Y₀ i))
local notation "𝓖" => Ginkgo.transport r
local notation "𝑱₀" => (24*C*w)
local notation "𝑽₀" => (2*C*w)

variable {G₀ : Bool → Site L → Site L → Site L → Wave (Mirror.Space I (Site L))}

def send (r : ℝ) (i : I) (S : Finset 𝑲) (U : 𝑲 → 𝑲 → 𝑲 → 𝑿) :=
  -Ginkgo.transport r i (Rowan.low S) U

theorem active {U : 𝑲 → 𝑲 → 𝑲 → 𝑿} {i : I}
    (h : send r i S U k u v ≠ 0) : ∃ P, U k u P ≠ 0 := by
  by_contra! he
  apply h
  simp [send,Ginkgo.transport,he]

theorem plus (i : I) (r : ℝ) (S : Finset 𝑲) (U V : 𝑲 → 𝑲 → 𝑲 → 𝑿) :
    send r i S (U+V) = send r i S U + send r i S V := by
  funext k u v
  simp only [send,Ginkgo.transport,Pi.add_apply,Pi.neg_apply,map_add,smul_add,sum_add_distrib]
  abel

theorem sum (r : ℝ) (i : I) (S : Finset 𝑲)
    (h : ∀ o, Fennel.bill σ ((-((4*a:ℝ):ℂ)) • Ginkgo.transport r i (Rowan.low S)
      (A o) - G₀ o) ≤ H) :
    Fennel.bill (E:=𝑿) σ (((4*a:ℝ):ℂ) • send r i S (∑ o, A o) - (∑ o, G₀ o)) ≤ 4*H := by
  simp only [Fintype.sum_bool,plus,smul_add]
  rw [add_sub_add_comm]
  have hh (o) : Fennel.bill σ (((4*a:ℝ):ℂ) • send r i S (A o)-G₀ o) ≤ H := by
    simpa only [send,smul_neg,neg_smul] using h o
  refine (Fennel.split ..).trans ?_
  linarith only [hh true,hh false]

end Hemp
end Moat
