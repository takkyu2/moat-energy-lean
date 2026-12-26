module

public import Moat.ArcFillRadial
public import Moat.ArcFillGeometry

/-! # Scale conditions for the re-emission of the endpoint pair
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace ArcFill
open FourLeg Slice Chords
variable {Z D β ρ : ℝ}
variable {L : ℕ} [NeZero L] {Q P k l p q x y z u : Site L}
    {t a b c d ε C H r w h : ℝ} {T U : Duet.Kernel L} {f g : Site L → ℝ}
    {A B F G W : Array4 L ℝ} {s : Finset (Site L)}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
structure Grid (L : ℕ) [NeZero L] (β Z h D H C ρ : ℝ) : Prop where
  factor : LogShell.Constants β Z 256
  box : 4 ∣ L
  thick : 0 < H
  grid : 1 ≤ H*L
  inner : H ≤ ρ
  narrow : ρ ≤ h
  span : h ≤ D
  outer : Z^3*D ≤ 1
  fine : 2*Atlas.step L*Z ≤ h
  wide : 1 ≤ C

def shape (Q : Site L) (h D C ρ : ℝ) (f : Site L → ℝ) (A : Array4 L ℝ) :=
  ∀ k l p q, k+l+p+q = 𝑺+Q → A k l p q ≠ 0 →
    h ≤ f k ∧ f k ≤ D ∧ gap (k-Q) 0 ≤ C*f k ∧ gap (p-𝑺) 0 ≤ ρ

variable (m : Grid L β Z h D H C ρ)
local notation "𝑸" => 𝑺+Q
local notation "𝑹" => repair (𝑺+Q) β Z f A
include m
theorem Grid.rho : 0 < ρ := m.thick.trans_le m.inner
theorem Grid.low : 0 < h := m.rho.trans_le m.narrow
theorem Grid.upper : D ≤ 1 :=
  (le_mul_of_one_le_left (m.low.le.trans m.span)
    (one_le_pow₀ m.factor.one)).trans m.outer
theorem Grid.unit : h ≤ 1 := m.span.trans m.upper
theorem Grid.fits : 1 ≤ ρ*L :=
  m.grid.trans (mul_le_mul_of_nonneg_right m.inner (by positivity))
theorem Grid.steps : 1 ≤ h*L :=
  m.fits.trans (mul_le_mul_of_nonneg_right m.narrow (by positivity))

theorem Grid.cluster (hs : shape Q h D C ρ f A) :
    Slice.cluster (𝑺+Q) Q f h C A := by
  intro k l p q hx ha
  obtain ⟨hh,hd,hg,_⟩ := hs k l p q hx ha
  exact ⟨hh,hd.trans m.upper,hg⟩

theorem Grid.law (hs : shape Q h D C ρ f A) (k p : Site L) (he : line (𝑺+Q) A k p ≠ 0) :
    h ≤ f k ∧ (∑ q, ArcFill.law β Z f k q) = 1 ∧
      ∑ q, ArcFill.law β Z f k q^2 ≤ Z^2/𝑽/f k := by
  obtain ⟨l,q,hx,ha⟩ := nonempty he
  obtain ⟨hh,hd,_⟩ := hs k l p q hx ha
  have hz := m.factor.pos
  exact ⟨hh,law_bound m.factor m.box (m.low.trans_le hh)
    (m.fine.trans hh) ((mul_le_mul_of_nonneg_left hd (by positivity)).trans m.outer)⟩

theorem Grid.same (hs : shape Q h D C ρ f A) :
    face (𝑺+Q) (back A) = face (𝑺+Q) (back 𝑹) :=
  ArcFill.same fun k p he => (m.law hs k p he).2.1

theorem Grid.radial (hs : shape Q h D C ρ f A)
    (hq : ∀ k l p q, k+l+p+q = 𝑺+Q → A k l p q ≠ 0 → height q ≤ H) :
    Slice.radial (𝑺+Q) f 𝑹 ≤ (32000*4*H)*Z^2/h * Slice.radial (𝑺+Q) f A := by
  have ht := m.thick
  exact ArcFill.radial m.low (by positivity)
    (fun k p he => ⟨(m.law hs k p he).1,(m.law hs k p he).2.2⟩)
    (fun k l p q hx ha => mem_shell.mpr (hq k l p q hx ha)) (strip_area ht m.grid)

end ArcFill
end Moat
