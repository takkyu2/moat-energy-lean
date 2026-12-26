module

public import Moat.MintResult

/-! # A signed endpoint model for the incoming amplitude
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Hyssop
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Axial
open Contour LZ Tiles Moat.Balsa Moat.Tansy Moat.Quill Moat.Flax
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Z : Finset (Site L)} {n ε x C w α B θ a e b H r : ℝ}
    {k l v P q ζ : Site L} {o i : Bool} {z : Size}
    {Y : Bool → Site L → E} {φ : Momentum → ℝ}
    {T : Skein.Input L (Bool × Axial.Label L) E}
local notation "𝑉" => volume L
local notation "𝜎" => z.σ
local notation "𝜃" => z.θ
local notation "𝒳" => (Cloud.part L z.u)
local notation "𝑩" => z.w/(32*C)
local notation "𝑼" => z.α
local notation "𝒲" => (8*(C*z.w))
local notation "𝔇" => (Tansy.added 𝒳 Z 8 z.w 𝑩 𝑼 φ T)
local notation "𝜹" => (2*((8:ℕ):ℝ)*z.u)
local notation "𝜂" => (C*(z.w⁻¹*(12*(2*𝜹))))
local notation "𝑯" => (z.w/n*𝑉)
set_option exponentiation.threshold 5000

def sign (o : Bool) (ζ : Site L) := (Balsa.signed o ζ).choose

theorem close (h : Ribbon.Scale x L α B w) (hz : height ζ ≤ w) (hj : jac o ζ ≤ x^360) :
    ‖land (spin L o (sign o ζ) ζ)-LZ.Q‖ ≤ x^350 := by
  refine Balsa.close h.toSmall ?_ ?_ (Balsa.signed o ζ).choose_spec
  · rw [spin_height]
    exact hz.trans (h.high.trans h.mono)
  rw [spin_jac]
  exact hj

def weight (w : ℝ) (φ : Momentum → ℝ) (P ζ : Site L) (o : Bool) :=
  Tansy.raw w φ o (sign o ζ) P

def ideal (w n : ℝ) (φ : Momentum → ℝ) (Y : Bool → Site L → E) (P q : Site L) :=
  ((4*n:ℝ):ℂ)⁻¹ • Lagoon.combine (weight w φ P (P+q)) Y (P+q)

theorem scaled (hn : 0 < n) (w : ℝ) (φ : Momentum → ℝ) (Y : Bool → Site L → E)
    (P q : Site L) :
    ((4*n:ℝ):ℂ) • ideal w n φ Y P q = Lagoon.combine (weight w φ P (P+q)) Y (P+q) := by
  rw [ideal,smul_inv_smul₀ (by exact_mod_cast (by positivity : (4*n:ℝ) ≠ 0))]

theorem live (hv : ideal w n φ Y P q ≠ 0) :
    ∃ o, Tansy.raw w φ o (sign o (P+q)) P ≠ 0 ∧ fourier (Y o) (P+q) ≠ 0 := by
  by_contra! h
  refine hv ?_
  unfold ideal Lagoon.combine
  rw [sum_eq_zero,smul_zero]
  intro o _
  by_cases he : Tansy.raw w φ o (sign o (P+q)) P = 0
  · simp [weight,he]
  rw [h _ he,smul_zero]

end Hyssop
end Moat
