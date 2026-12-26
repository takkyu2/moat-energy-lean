module

public import Moat.RulerGrid
public import Moat.ConduitPrice
public import Moat.Constants
public import Moat.TrayPropagator

/-! # Absorption of finitely many constants, including the coupling
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ruler
open Moat.Quill Moat.Chords Moat.Spectral Moat.Cloud Moat.Pane Moat.Aperture
variable {L N : ℕ} {x y θ p : ℝ}
local notation "𝒛" => sizes L x y θ p
local notation "𝒔" => (x^800*y^(1000000000:ℤ))
local notation "𝒗" => (p+16*𝒔)
local notation "𝑽" => volume L
local notation "𝒁" => pieces L 𝒔
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝒘" => (x^800/y)
local notation "𝛂" => (y^(-100000:ℤ))
local notation "𝒅" => (x^400*y^(-1000:ℤ))
local notation "𝛔" => (x^800*y^(-2000000000:ℤ))
local notation "𝒖" => (x^800*y^(-2500000000:ℤ))
local notation "𝒃" => (y^(10000000:ℤ))
local notation "𝒕" => (x^1200*y^(400:ℤ))
local notation "𝜈" => (2*x^800)
local notation "𝒎" => (2*x^1200)
local notation "𝒏" => x^1600
set_option exponentiation.threshold 6000

def spans (y f : ℝ) : Prop := 1/y ≤ f ∧ f ≤ y

def ample (a y : ℝ) : Prop :=
  spans y a ∧ spans y Contour.phaseI ∧ spans y Conduit.frameBudget ∧
    spans y (Tray.premium 6) ∧ spans y (Tray.premium 8)

theorem spans_eventually {f : ℝ} (hf : 0 < f) : ∀ᶠ y in atTop, spans y f := by
  filter_upwards [eventually_ge_atTop f,eventually_ge_atTop (1/f)] with y h h'
  exact ⟨(div_le_iff₀ (hf.trans_le h)).mpr
    (by rw [mul_comm];exact (div_le_iff₀ hf).mp h'),h⟩

theorem ample_eventually {a : ℝ} (ha : 0 < a) : ∀ᶠ y in atTop, ample a y := by
  filter_upwards [spans_eventually ha,spans_eventually Contour.phaseI_pos,
    spans_eventually Conduit.budget_pos,spans_eventually (Tray.premium_pos 6),
    spans_eventually (Tray.premium_pos 8)] with y h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

namespace Base
variable (s : Base L x y)
include s

theorem fixed {f : ℝ} (h : spans y f) : Range s f 0 0 (-1) 1 :=
  (s.unit.div s.log_base).weaken h.1 h.2 s.log_base

theorem phase {a : ℝ} (h : ample a y) : Range s Contour.phaseI 0 0 (-1) 1 :=
  s.fixed h.2.1

theorem budget {a : ℝ} (h : ample a y) : Range s Conduit.frameBudget 0 0 (-1) 1 :=
  s.fixed h.2.2.1

theorem six {a : ℝ} (h : ample a y) : Range s (Tray.premium 6) 0 0 (-1) 1 :=
  s.fixed h.2.2.2.1

theorem eight {a : ℝ} (h : ample a y) : Range s (Tray.premium 8) 0 0 (-1) 1 :=
  s.fixed h.2.2.2.2

end Base

end Ruler
end Moat
