module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Ground energy of a square-lattice Bose gas with a curve of band minima

The eight targets at the end form the Challenge. All supporting definitions are
given here. The proofs are in an independent Solution module. The main targets
are `Moat.canonical_mk`, `Moat.mk` and `Moat.energy_expansion`.

The lattice spacing is one. Fix the energy unit γ > 0 and the coupling ratio
u = U₀/γ > 0, or impose the hard-core constraint. Take the canonical limit at
density 0 < n < 1, then let n tend to zero from above. The main claim fixes the
constant inside the square root, including its dependence on u.
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset
open scoped ComplexConjugate InnerProductSpace

/-! ## Finite-support occupation amplitudes -/
section
variable {ι : Type}

/-- Complex inner product on finitely supported amplitudes, linear in its second argument. -/
def pairing (x y : ι →₀ ℂ) : ℂ := ∑ i ∈ y.support, conj (x i) * y i

/-- The same sum over any finite set containing the support of the second argument. -/
theorem pairing_eq_sum (x y : ι →₀ ℂ) (s : Finset ι) (h : y.support ⊆ s) :
    pairing x y = ∑ i ∈ s, conj (x i) * y i := by
  refine sum_subset h fun i _ hi => ?_
  simp [Finsupp.notMem_support_iff.mp hi]

/-- The square of the occupation norm is the sum of the squared moduli. -/
theorem pairing_self (x : ι →₀ ℂ) :
    (pairing x x).re = ∑ i ∈ x.support, Complex.normSq (x i) := by
  simp [pairing, Complex.re_sum, Complex.normSq_apply]

/-- Positivity and sesquilinearity of the occupation-basis inner product. -/
@[instance_reducible] def ketCore (ι : Type) : InnerProductSpace.Core ℂ (ι →₀ ℂ) where
  inner := pairing
  conj_inner_symm x y := by
    change conj (pairing y x) = pairing x y
    rw [pairing_eq_sum _ _ (x.support ∪ y.support) subset_union_left,
      pairing_eq_sum x y _ (subset_union_right (s₁ := x.support))]
    simp [map_sum, mul_comm]
  re_inner_nonneg x := by
    change 0 ≤ (pairing x x).re
    rw [pairing_self]
    exact sum_nonneg fun i _ => Complex.normSq_nonneg _
  add_left x y z := by simp [pairing, add_mul, sum_add_distrib]
  smul_left x y c := by simp [pairing, mul_assoc, mul_sum]
  definite x h := by
    have h' := pairing_self x
    rw [h, Complex.zero_re] at h'
    ext i
    by_cases hi : i ∈ x.support
    · exact Complex.normSq_eq_zero.mp
        ((sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (x j))).mp h'.symm i hi)
    · exact Finsupp.notMem_support_iff.mp hi

/-- The ℓ² norm induced by this inner product. -/
scoped instance ketNorm (ι : Type) : NormedAddCommGroup (ι →₀ ℂ) :=
  (ketCore ι).toNormedAddCommGroup
end

section
/-- A configuration assigns a natural occupation to every site, with no fixed upper cutoff. -/
abbrev Occ (X : Type) := X → ℕ
/-- A finite linear combination of occupation basis vectors. -/
abbrev Wave (X : Type) := Occ X →₀ ℂ

variable {X : Type}

/-- One particle at x and zero particles elsewhere. -/
def atom (x : X) : Occ X := fun y => if y = x then 1 else 0

/-- Annihilation at a site, evaluated on the residual occupation. -/
def ann (x : X) : Module.End ℂ (Wave X) where
  toFun ψ := Finsupp.ofSupportFinite
    (fun m : Occ X => ↑(Real.sqrt ((m x : ℝ) + 1)) * ψ (m + atom x)) (by
      have h := ψ.support.finite_toSet.preimage
        (f := fun m => m + atom x) (add_left_injective (atom x)).injOn
      refine h.subset fun m hm => ?_
      change (↑(Real.sqrt ((m x : ℝ) + 1)) : ℂ) * ψ (m + atom x) ≠ 0 at hm
      exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hm))
  map_add' ψ φ := by ext m; simp [Finsupp.ofSupportFinite_coe, mul_add]
  map_smul' a ψ := by
    ext m
    simp [Finsupp.ofSupportFinite_coe, mul_left_comm]

section Particle
variable [Fintype X]
/-- Sum of all site occupations. -/
def number (m : Occ X) : ℕ := ∑ x, m x

/-- Every configuration in the support has exactly N particles. -/
def Fixed (N : ℕ) (ψ : Wave X) : Prop := ∀ m ∈ ψ.support, number m = N
end Particle
end

/-! ## Periodic finite box and physical energy -/
open Filter Topology

-- Give the standard proofs for numerals stable names across module boundaries.
namespace SpecNumerals
/-- Evidence for the numeral 2 in the model. -/
theorem two : Nat.AtLeastTwo 2 := inferInstance
/-- Evidence for the numeral 4 in the contour parametrization. -/
theorem four : Nat.AtLeastTwo 4 := inferInstance
/-- Evidence for the numerator 5 of the dilute exponent. -/
theorem five : Nat.AtLeastTwo 5 := inferInstance
end SpecNumerals

section
attribute [local instance 2000] SpecNumerals.two SpecNumerals.four SpecNumerals.five

/-- Dimensionless coupling. The hard-core branch carries no finite potential. -/
inductive Repulsion
  | finite (u : ℝ) (positive : 0 < u)
  | hard

/-- The on-site coupling in units of γ. For hard core the constraint is imposed on states. -/
def Repulsion.strength : Repulsion → ℝ
  | .finite u _ => u
  | .hard => 0

/-- Inverse coupling, with 1/∞ interpreted as zero. -/
def Repulsion.inverse (u : Repulsion) := u.strength⁻¹

/-- Two real components of crystal momentum. -/
abbrev Momentum := ℝ × ℝ

/-- Dimensionless signed dispersion factor. -/
def g (q : Momentum) : ℝ := Real.cos q.1 + Real.cos q.2 - 1

/-- Single-particle band energy with overall scale γ. -/
def dispersion (γ : ℝ) (q : Momentum) := γ * (g q)^2

/-- Sites of a periodic square of side L in lattice units. -/
abbrev Site (L : ℕ) := ZMod L × ZMod L

/-- Unit step along the first lattice axis. -/
def ex (L : ℕ) : Site L := (1,0)
/-- Unit step along the second lattice axis. -/
def ey (L : ℕ) : Site L := (0,1)

/-- Number of sites, viewed as a real number. -/
def volume (L : ℕ) : ℝ := (L : ℝ)^2
/-- Particle number per site. -/
def density (L N : ℕ) := (N : ℝ) / volume L

section
variable {X : Type}

/-- Only the hard-core sector imposes the sitewise bound of one. -/
def Allowed (u : Repulsion) (m : Occ X) : Prop :=
  u = .hard → ∀ x, m x ≤ 1

/-- Every configuration with nonzero amplitude obeys the chosen constraint. -/
def Fits (u : Repulsion) (ψ : Wave X) : Prop :=
  ∀ m ∈ ψ.support, Allowed u m

/-- Expectation of the sum of nₓ(nₓ−1) on a normalized state. -/
def pairs [Fintype X] (ψ : Wave X) := ∑ x, ‖ann x (ann x ψ)‖ ^ 2

variable [Fintype X]

/-- A unit vector in the chosen canonical sector. -/
structure State (u : Repulsion) (N : ℕ) (ψ : Wave X) : Prop where
  fixed : Fixed N ψ
  fits : Fits u ψ
  unit : ‖ψ‖ = 1
end

section Box
variable {L : ℕ}

/-- The real-space square root of the kinetic energy with its sign. -/
def stencil {E : Type} [AddCommGroup E] [Module ℂ E] (v : Site L → E) (x : Site L) : E :=
  (1/2 : ℂ) • (v (x + ex L) + v (x - ex L) + v (x + ey L) + v (x - ey L)) - v x

/-- Signed kinetic stencil applied to the site annihilators. -/
def ga (x : Site L) : Module.End ℂ (Wave (Site L)) :=
  stencil ann x

variable [NeZero L]

/-- Dimensionless kinetic energy, the sum of the squared stencil norms. -/
def kinetic (ψ : Wave (Site L)) := ∑ x, ‖ga x ψ‖ ^ 2

/-- `u = U₀/γ`. Energy in units of γ. Compression is imposed by `State`. -/
def form (u : Repulsion) (ψ : Wave (Site L)) : ℝ :=
  kinetic ψ + (u.strength / 2) * pairs ψ

/-- Values of the quadratic form in the normalized N-particle sector. -/
def levels (u : Repulsion) (L : ℕ) [NeZero L] (N : ℕ) : Set ℝ :=
  {a | ∃ ψ : Wave (Site L), State u N ψ ∧ a = form u ψ}

/-- Total ground energy on the canonical sector in units of γ.
Use only when the sector is inhabited. -/
def ground (u : Repulsion) (L : ℕ) [NeZero L] (N : ℕ) : ℝ := sInf (levels u L N)

/-- Dimensionless per-site energy. The dummy zero-side value is never sampled
on the tail of a thermodynamic sequence. -/
def box (u : Repulsion) (L N : ℕ) : ℝ :=
  if h : L = 0 then 0 else
    letI : NeZero L := ⟨h⟩
    ground u L N / volume L
end Box

/-- Dimensionless energy per site, defined using the canonical sequence with floor rounding. -/
def reduced (u : Repulsion) (n : ℝ) :=
  limUnder atTop (fun L : ℕ => box u L ⌊n * volume L⌋₊)

/-- Energy per site in physical units, γ > 0. -/
def energy (γ : ℝ) (u : Repulsion) (n : ℝ) := γ * reduced u n

namespace Spec

/-- Fourier annihilator normalized by the square root L of the number of sites. -/
def ak {L : ℕ} [NeZero L] (k : Site L) (ψ : Wave (Site L)) :=
  ∑ x : Site L, conj (ZMod.stdAddChar (k.1*x.1 + k.2*x.2) / (L : ℂ)) • ann x ψ

open scoped Real in
/-- Momentum represented by a pair of residue classes, in units of 2π/L. -/
def q {L : ℕ} [NeZero L] (k : Site L) : Momentum :=
  (2 * π * (k.1.val / (L : ℝ)), 2 * π * (k.2.val / (L : ℝ)))

/-- In the hard-core sector the interaction vanishes. In the finite branch the
on-site coefficient in physical units is γu/2. -/
def FiniteModel : Prop :=
  ∀ (L N : ℕ) [NeZero L] (u : Repulsion) (γ : ℝ), 0 < γ →
    (u = .hard → N ≤ L^2) →
    (∃ ψ : Wave (Site L), State u N ψ ∧ ground u L N = form u ψ) ∧
    ∀ ψ : Wave (Site L), State u N ψ →
      ground u L N ≤ form u ψ ∧
      (∑ k, ‖ak k ψ‖ ^ 2) = N ∧
      γ * form u ψ = (∑ k, dispersion γ (q k) * ‖ak k ψ‖ ^ 2) +
        (γ * u.strength / 2) * ∑ m ∈ ψ.support,
          (∑ x, (m x : ℝ) * (m x - 1 : ℝ)) * ‖ψ m‖ ^ 2

/-- Convergence along all sequences of physical box sides and integer particle
numbers. At densities in (0,1) even hard-core feasibility holds on every tail. -/
def Bulk (u : Repulsion) (n e : ℝ) : Prop :=
  ∀ L N : ℕ → ℕ, Tendsto L atTop atTop →
    Tendsto (fun j => density (L j) (N j)) atTop (𝓝 n) →
    Tendsto (fun j => box u (L j) (N j)) atTop (𝓝 e)

/-- At each density in (0,1) there is a unique common canonical limit. -/
def Thermodynamic : Prop :=
  ∀ (u : Repulsion) (n : ℝ), 0 < n → n < 1 → ∃! e, Bulk u n e

end Spec

/-! ## The eight open arcs of the zero set and their coarea measure -/
open Real
/-- The positive dilute logarithm log(1/n) for n below one. -/
def ell (n : ℝ) := log (1/n)
/-- Leading energy scale without the band factor or the contour constant. -/
def diluteScale (n : ℝ) := n ^ (5/2 : ℝ) / √(ell n)

namespace Contour

/-- Moat in the principal momentum square. -/
def curve : Set Momentum :=
  {q | |q.1| ≤ π ∧ |q.2| ≤ π ∧ g q = 0}

/-- First interchange the coordinates if requested, then choose their signs. -/
abbrev Arc := Bool × Bool × Bool

/-- Sign of a reflected coordinate. -/
def sign (s : Bool) : ℝ := if s then -1 else 1

/-- Cosine coordinate on a fundamental arc. -/
def coord (z : ℝ) := z^4 / 2
/-- First coordinate on the positive fundamental arc. -/
def xangle (z : ℝ) := arccos (coord z)
/-- Second coordinate on the positive fundamental arc. -/
def yangle (z : ℝ) := arccos (1-coord z)

/-- Signed coordinate permutation determined by the arc label. -/
def act (e : Arc) (x y : ℝ) : Momentum :=
  (sign e.2.1 * (if e.1 then y else x),sign e.2.2 * (if e.1 then x else y))

/-- Parametrization of one of the eight arcs for 0 < z < 1. -/
def arc (e : Arc) (z : ℝ) := act e (xangle z) (yangle z)

/-- Gradient of the signed band factor. -/
def grad (p : Momentum) : Momentum := (-sin p.1,-sin p.2)

/-- Absolute Jacobian factor relative to the momentum (π/2,0). -/
def J (q : Momentum) : ℝ := |sin q.2|
/-- Angular cost in the normal resolvent. -/
def cost (q : Momentum) : ℝ := 4 * π * J q

/-- First positive sine on the fundamental arc. -/
def sx (z : ℝ) := √(1 - (coord z)^2)
/-- Second positive sine divided by z², extended to z = 0. -/
def sy (z : ℝ) := √(1 - z^4/4)

/-- Smooth part of the coarea density on a fundamental arc. -/
def baseWeight (z : ℝ) := 2 / ((2*π)^2 * sx z * sy z)

/-- Coarea measure density including the Brillouin-zone normalization. -/
def density (z : ℝ) := z * baseWeight z

open MeasureTheory

/-- Integral in the coarea measure, summed over the eight open arcs. -/
def omega (F : Momentum → ℝ) : ℝ :=
  ∑ e : Arc, ∫ z in Set.Ioo (0:ℝ) 1, density z * F (arc e z)

/-- Absolute integrability in the coarea measure on each open arc. -/
def ArcIntegrable (F : Momentum → ℝ) : Prop :=
  ∀ e : Arc, IntegrableOn (fun z => density z * F (arc e z)) (Set.Ioo (0:ℝ) 1)

/-- Leading contour constant 𝓘. -/
def phaseI := π * omega (fun q => (√(cost q))⁻¹)

/-- Contact constant C_D. -/
def contactD := π / (2*phaseI^2) * omega (fun q => √(cost q))

/-- Normal profile at angular cost c and rescaled normal coordinate t. -/
def radial (c t : ℝ) := c / (t^2 + c)

end Contour

/-! ## The finite parts determining the constant -/
open Contour
namespace LZ
open MeasureTheory

/-- Reference momentum on the positive horizontal axis. -/
def Q : Momentum := (π/2,0)
/-- Closed principal Brillouin square. -/
def zone : Set Momentum := Set.Icc (-π) π ×ˢ Set.Icc (-π) π

/-- Two-body dimensionless kinetic energy at total momentum P. -/
def h₂ (P k : Momentum) := (g k)^2 + (g (P-k))^2

/-- Inverse two-body energy for total momentum Q−q above the threshold a², zero at or below it. -/
def cutoff (q : Momentum) (a : ℝ) (k : Momentum) :=
  if a^2 < h₂ (Q-q) k then 1 / h₂ (Q-q) k else 0

/-- Truncated zone average with its leading logarithmic divergence removed. -/
def finitePart (q : Momentum) (a : ℝ) :=
  (∫ k in zone, cutoff q a k) / (2*π)^2 - log (1/a) / (π*J q)

/-- (LZ1). The assertion that this limit exists is part of Spec.LZ1 below. -/
def R (q : Momentum) := limUnder (𝓝[>] 0) (finitePart q)

/-- Linear change of the signed band factor along displacement D. -/
def shift (D q : Momentum) := (grad q).1 * D.1 + (grad q).2 * D.2
/-- Translated normal coordinate. -/
def moved (D q : Momentum) (t : ℝ) := t + shift D q
/-- Normal resolvent profile on the arc at q. -/
def Z (q : Momentum) (t : ℝ) := radial (cost q) t
/-- Sum of the original and translated profiles. -/
def Zsum (D q : Momentum) (t : ℝ) := Z q t + Z q (moved D q t)

/-- Kinetic denominator before adding the angular cost. -/
def a₀ (D q : Momentum) (t : ℝ) := D.1^2 + t^2 + (moved D q t)^2
/-- Denominator with the additional angular cost. -/
def a₁ (D q : Momentum) (t : ℝ) := a₀ D q t + 2 * cost q

/-- Integral of the reciprocal shifted denominator in the normal direction. -/
def kRow (D q : Momentum) := ∫ t : ℝ, 1 / a₁ D q t
/-- Normal integral weighted by the two profiles. -/
def nRow (D q : Momentum) := ∫ t : ℝ, Zsum D q t / a₁ D q t
/-- Contour integral of the denominator row. -/
def K (D : Momentum) := omega (kRow D)
/-- Contour integral of the weighted row. -/
def N (D : Momentum) := omega (nRow D)
/-- Displacement-dependent minimizer of the quadratic correction. -/
def dStar (D : Momentum) := -(N D) / K D

/-- Integrand of the first finite contribution to the subleading constant. -/
def first (q : Momentum) (t : ℝ) :=
  (Z q t)^2 * (R q - log |t| / (π*J q))

/-- The subtraction is inside the integral. Neither summand is required to
have a finite integral in the four variables separately. -/
def difference (D q : Momentum) (t d : ℝ) :=
  (Zsum D q t + d)^2 / a₁ D q t - ((Z q t)^2 + (Z q (moved D q t))^2) / a₀ D q t

/-- Subtracted integrand evaluated at the minimizing displacement profile. -/
def second (D q : Momentum) (t : ℝ) := difference D q t (dStar D)

/-- Product of Lebesgue measure on the open parameter interval and the normal line. -/
abbrev chartMeasure : Measure (ℝ × ℝ) :=
  (MeasureTheory.volume.restrict (Set.Ioo 0 1)).prod MeasureTheory.volume

/-- Lebesgue measure in the displacement plane times the chart measure. -/
abbrev fullMeasure : Measure (Momentum × (ℝ × ℝ)) :=
  MeasureTheory.volume.prod chartMeasure

/-- First contribution including the arc density. -/
def firstChart (e : Arc) (x : ℝ × ℝ) :=
  Contour.density x.1 * first (arc e x.1) x.2

/-- Subtracted contribution including the arc density. -/
def secondChart (e : Arc) (x : Momentum × (ℝ × ℝ)) :=
  Contour.density x.2.1 * second x.1 (arc e x.2.1) x.2.2

/-- Integrated finite part of two-body scattering. -/
def B₁ := (∑ e, ∫ x, firstChart e x ∂chartMeasure) / 2
/-- Integrated correction from the displaced profiles. -/
def B₂ := (∑ e, ∫ x, secondChart e x ∂fullMeasure) / (2*(2*π)^2)
/-- Sum of the two finite contributions. -/
def B := B₁ + B₂

end LZ

/-- Additive shift inside the squared inverse energy, including the finite-coupling term. -/
def Bstar (u : Repulsion) := 2 * LZ.B / phaseI + phaseI * contactD * u.inverse

/-- Leading logarithm plus its logarithm. -/
def twiceLog (n : ℝ) := ell n + log (ell n)
/-- Leading scale with the second logarithm included. -/
def E₀ (n : ℝ) := n^(5/2 : ℝ) / √(twiceLog n)
/-- Subleading scale at which the first dependence on u enters. -/
def E₁ (n : ℝ) := E₀ n / twiceLog n

/-- Squared inverse energy after subtracting both logarithms. -/
def residual (γ : ℝ) (u : Repulsion) (n : ℝ) :=
  (γ * n^(5/2 : ℝ) / (phaseI * energy γ u n))^2 - ell n - log (ell n)

/-! ## Convergence obligations and dilute limits -/
namespace Spec
open LZ MeasureTheory

/-- Existence of the scattering finite part away from the two axial endpoints with J = 0. -/
def LZ1 : Prop := ∀ q ∈ curve, 0 < J q →
  (∀ a : ℝ, 0 < a → IntegrableOn (cutoff q a) zone) ∧
  Tendsto (finitePart q) (𝓝[>] 0) (𝓝 (R q))

/-- Convergence of the response integrals, strict positivity of K and bounds on dStar. -/
def LZ2 : Prop := ∀ D : Momentum,
  (∀ q ∈ curve, 0 < J q →
    Integrable (fun t => 1 / a₁ D q t) ∧ Integrable (fun t => Zsum D q t / a₁ D q t)) ∧
  ArcIntegrable (kRow D) ∧ ArcIntegrable (nRow D) ∧ 0 < K D ∧
  -2 ≤ dStar D ∧ dStar D ≤ 0

/-- Absolute integrability of both chart contributions, with the subtraction taken pointwise. -/
def LZ3 : Prop := ∀ e : Arc,
  Integrable (firstChart e) chartMeasure ∧ Integrable (secondChart e) fullMeasure

/-- Normalized energy difference for two arbitrary fixed couplings, including hard core. -/
def AF14 (γ : ℝ) (u v : Repulsion) : Prop :=
  Tendsto (fun n => (energy γ v n - energy γ u n) / (γ * diluteScale n / ell n))
    (𝓝[>] 0) (𝓝 (contactD / 2 * (u.inverse - v.inverse)))

/-- The additive expansion through order E₁. -/
def Additive (γ : ℝ) (u : Repulsion) : Prop :=
  Tendsto (fun n => (energy γ u n / γ - E₀ n / phaseI) / E₁ n)
    (𝓝[>] 0) (𝓝 (-LZ.B / phaseI^2 - contactD / 2 * u.inverse))

/-- Eventual positivity and convergence of the residual to the full constant. -/
def MK1 (γ : ℝ) (u : Repulsion) : Prop :=
  (∀ᶠ n in 𝓝[>] (0:ℝ), 0 < energy γ u n) ∧
  Tendsto (residual γ u) (𝓝[>] 0) (𝓝 (Bstar u))

/-- Integral convergence and MK1 for every positive band scale and each fixed coupling. -/
def MK : Prop := LZ1 ∧ LZ2 ∧ LZ3 ∧ ∀ γ : ℝ, 0 < γ → ∀ u : Repulsion, MK1 γ u

end Spec

/-! ## Ordered on-site pairs for arbitrary choices of finite-box ground states -/
namespace Contact

/-- Positive integer side length and canonical particle number. -/
abbrev Box := ℕ+ × ℕ
/-- Fixed target density paired with a finite box. -/
abbrev Index := ℝ × Box
/-- A strictly positive, finite, dimensionless coupling. -/
abbrev Coupling := {u : ℝ // 0 < u}

/-- Embedding of a finite coupling into the interaction type. -/
def rep (u : Coupling) : Repulsion := .finite u.val u.property

/-- Infinite volume with particle density tending to n along arbitrary boxes. -/
def boxes (n : ℝ) : Filter Box :=
  comap (fun b : Box => (b.1.val,density b.1.val b.2)) (atTop ×ˢ 𝓝 n)

/-- The box is taken to infinity at each fixed strictly positive n.
The size from which a bound holds may depend on n. -/
def dilute : Filter Index := (𝓝[>] (0:ℝ)).bind fun n => (boxes n).map (Prod.mk n)

/-- All normalized minimizing vectors in the specified finite sector. -/
abbrev Ground (u : Coupling) (b : Box) :=
  {ψ : Wave (Site b.1.val) // State (rep u) b.2 ψ ∧
    ground (rep u) b.1.val b.2 = form (rep u) ψ}

/-- A choice is allowed to depend on the fixed density as well as on the box.
The specifications quantify over *all* such choices. -/
abbrev Family (u : Coupling) := (p : Index) → Ground u p.2

/-- Site average of the expected ordered on-site pair count. -/
def sitePairs {u : Coupling} (s : Family u) (p : Index) :=
  pairs (s p).val / volume p.2.1.val

/-- Density scale for the contact at fixed finite coupling. -/
def scale (n : ℝ) := diluteScale n / ell n

/-- Site pair density divided by the contact scale. -/
def response {u : Coupling} (s : Family u) (p : Index) := sitePairs s p / scale p.1

end Contact

namespace Spec
open Contact

/-- Universal limit for every family of finite-coupling ground states. -/
def AF3 : Prop := ∀ (u : Coupling) (s : Family u),
  Tendsto (response s) dilute (𝓝 (contactD / (u.val)^2))

end Spec

end
open Real Contour

/-! ## The eight comparison targets -/

/-- Finite-volume variational principle and dispersion, canonical limit and full theorem MK. -/
theorem canonical_mk : Spec.FiniteModel ∧ Spec.Thermodynamic ∧ Spec.MK := by sorry

/-- Coefficient integrals and the dilute expansion for every fixed interaction. -/
theorem mk : Spec.MK := by sorry

/-- Physical energy per site along every canonical sequence at a fixed density. -/
theorem canonical_limit (γ : ℝ) (u : Repulsion) {n : ℝ} (hn : 0 < n) (hn' : n < 1)
    (L N : ℕ → ℕ) (hL : Tendsto L atTop atTop)
    (hN : Tendsto (fun j => density (L j) (N j)) atTop (𝓝 n)) :
    Tendsto (fun j => γ * box u (L j) (N j)) atTop (𝓝 (energy γ u n)) := by sorry

/-- The two contour weights are integrable and both normalization constants are positive. -/
theorem contour_constants :
    Contour.ArcIntegrable (fun q => (Real.sqrt (Contour.cost q))⁻¹) ∧
    Contour.ArcIntegrable (fun q => Real.sqrt (Contour.cost q)) ∧
    0 < Contour.phaseI ∧ 0 < Contour.contactD := by sorry

/-- Positive denominator and a remainder tending to zero independently of γ for fixed u. -/
theorem energy_expansion (u : Repulsion) :
    ∃ r : ℝ → ℝ, Tendsto r (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ n in 𝓝[>] (0:ℝ), 0 < ell n + log (ell n) + Bstar u + r n ∧
        ∀ γ : ℝ, 0 < γ → energy γ u n =
          γ * n^(5/2:ℝ) / (phaseI * √(ell n + log (ell n) + Bstar u + r n)) := by sorry

/-- The same constant in the expansion in powers of the inverse logarithm. -/
theorem additive {γ : ℝ} (hγ : 0 < γ) (u : Repulsion) : Spec.Additive γ u := by sorry

/-- The first interaction-dependent coefficient of the energy difference. -/
theorem af14 {γ : ℝ} (hγ : 0 < γ) (u v : Repulsion) : Spec.AF14 γ u v := by sorry

/-- The ordered-pair density at finite u has normalized limit C_D / u². -/
theorem af3 : Spec.AF3 := by sorry

end Moat
