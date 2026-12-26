module

public import Moat.DiluteSpec
public import Moat.Radial
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Integral definitions, convergence obligations and the strong target (MK1)
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Filter Topology Real
open scoped ComplexConjugate InnerProductSpace

attribute [local instance 2000] SpecNumerals.two SpecNumerals.four SpecNumerals.five

open Contour
namespace LZ
open MeasureTheory

def Q : Momentum := (π/2,0)
def zone : Set Momentum := Set.Icc (-π) π ×ˢ Set.Icc (-π) π

def h₂ (P k : Momentum) := (g k)^2 + (g (P-k))^2

def cutoff (q : Momentum) (a : ℝ) (k : Momentum) :=
  if a^2 < h₂ (Q-q) k then 1 / h₂ (Q-q) k else 0

def finitePart (q : Momentum) (a : ℝ) :=
  (∫ k in zone, cutoff q a k) / (2*π)^2 - log (1/a) / (π*J q)

/-- (LZ1). The assertion that this limit exists is part of Spec.LZ1 below. -/
def R (q : Momentum) := limUnder (𝓝[>] 0) (finitePart q)

def shift (D q : Momentum) := (grad q).1 * D.1 + (grad q).2 * D.2
def moved (D q : Momentum) (t : ℝ) := t + shift D q
def Z (q : Momentum) (t : ℝ) := radial (cost q) t
def Zsum (D q : Momentum) (t : ℝ) := Z q t + Z q (moved D q t)

def a₀ (D q : Momentum) (t : ℝ) := D.1^2 + t^2 + (moved D q t)^2
def a₁ (D q : Momentum) (t : ℝ) := a₀ D q t + 2 * cost q

def kRow (D q : Momentum) := ∫ t : ℝ, 1 / a₁ D q t
def nRow (D q : Momentum) := ∫ t : ℝ, Zsum D q t / a₁ D q t
def K (D : Momentum) := omega (kRow D)
def N (D : Momentum) := omega (nRow D)
def dStar (D : Momentum) := -(N D) / K D

def first (q : Momentum) (t : ℝ) :=
  (Z q t)^2 * (R q - log |t| / (π*J q))

/-- The subtraction is inside the integral. Neither summand is required to
have a finite integral in the four variables separately. -/
def difference (D q : Momentum) (t d : ℝ) :=
  (Zsum D q t + d)^2 / a₁ D q t - ((Z q t)^2 + (Z q (moved D q t))^2) / a₀ D q t

def second (D q : Momentum) (t : ℝ) := difference D q t (dStar D)

abbrev chartMeasure : Measure (ℝ × ℝ) :=
  (MeasureTheory.volume.restrict (Set.Ioo 0 1)).prod MeasureTheory.volume

abbrev fullMeasure : Measure (Momentum × (ℝ × ℝ)) :=
  MeasureTheory.volume.prod chartMeasure

def firstChart (e : Arc) (x : ℝ × ℝ) :=
  Contour.density x.1 * first (arc e x.1) x.2

def secondChart (e : Arc) (x : Momentum × (ℝ × ℝ)) :=
  Contour.density x.2.1 * second x.1 (arc e x.2.1) x.2.2

def B₁ := (∑ e, ∫ x, firstChart e x ∂chartMeasure) / 2
def B₂ := (∑ e, ∫ x, secondChart e x ∂fullMeasure) / (2*(2*π)^2)
def B := B₁ + B₂

end LZ

def Bstar (u : Repulsion) := 2 * LZ.B / phaseI + phaseI * contactD * u.inverse

def twiceLog (n : ℝ) := ell n + log (ell n)
def E₀ (n : ℝ) := n^(5/2 : ℝ) / √(twiceLog n)
def E₁ (n : ℝ) := E₀ n / twiceLog n

def residual (γ : ℝ) (u : Repulsion) (n : ℝ) :=
  (γ * n^(5/2 : ℝ) / (phaseI * energy γ u n))^2 - ell n - log (ell n)

namespace Spec
open LZ MeasureTheory

def LZ1 : Prop := ∀ q ∈ curve, 0 < J q →
  (∀ a : ℝ, 0 < a → IntegrableOn (cutoff q a) zone) ∧
  Tendsto (finitePart q) (𝓝[>] 0) (𝓝 (R q))

def LZ2 : Prop := ∀ D : Momentum,
  (∀ q ∈ curve, 0 < J q →
    Integrable (fun t => 1 / a₁ D q t) ∧ Integrable (fun t => Zsum D q t / a₁ D q t)) ∧
  ArcIntegrable (kRow D) ∧ ArcIntegrable (nRow D) ∧ 0 < K D ∧
  -2 ≤ dStar D ∧ dStar D ≤ 0

def LZ3 : Prop := ∀ e : Arc,
  Integrable (firstChart e) chartMeasure ∧ Integrable (secondChart e) fullMeasure

def Leading (γ : ℝ) (u : Repulsion) : Prop :=
  Tendsto (fun n => energy γ u n / (γ * diluteScale n)) (𝓝[>] 0) (𝓝 (1/phaseI))

def LogLog (γ : ℝ) (u : Repulsion) : Prop :=
  Tendsto (fun n => (ell n / log (ell n)) *
    (phaseI * energy γ u n / (γ * diluteScale n) - 1)) (𝓝[>] 0) (𝓝 (-(1/2)))

def AF14 (γ : ℝ) (u v : Repulsion) : Prop :=
  Tendsto (fun n => (energy γ v n - energy γ u n) / (γ * diluteScale n / ell n))
    (𝓝[>] 0) (𝓝 (contactD / 2 * (u.inverse - v.inverse)))

def Additive (γ : ℝ) (u : Repulsion) : Prop :=
  Tendsto (fun n => (energy γ u n / γ - E₀ n / phaseI) / E₁ n)
    (𝓝[>] 0) (𝓝 (-LZ.B / phaseI^2 - contactD / 2 * u.inverse))

def MK1 (γ : ℝ) (u : Repulsion) : Prop :=
  (∀ᶠ n in 𝓝[>] (0:ℝ), 0 < energy γ u n) ∧
  Tendsto (residual γ u) (𝓝[>] 0) (𝓝 (Bstar u))

def MK : Prop := LZ1 ∧ LZ2 ∧ LZ3 ∧ ∀ γ : ℝ, 0 < γ → ∀ u : Repulsion, MK1 γ u

end Spec
end Moat
