module

public import Moat.ArcFillGrid

/-! # Scalar coefficients of all remaining contact contributions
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
variable (m : Grid L β Z h D H C ρ)
local notation "𝑸" => 𝑺+Q
local notation "𝑹" => repair (𝑺+Q) β Z f A
def fraction (Z H h : ℝ) := (32000*4*H)*Z^2/h
def headLoss (C H ρ h : ℝ) := 24*(144*ρ^2/h^2)+2*(12800*C*H/h)
def sideLoss (C ρ h : ℝ) :=
  16*(3*(144*ρ^2/h^2)+2*(144*C^2*(9+8*log (1/h))))
def loss (Z C H ρ h : ℝ) := 8*(headLoss C H ρ h + sideLoss C ρ h*fraction Z H h)

include m
theorem Grid.main (hs : shape Q h D C ρ f A)
    (hq : ∀ k l p q, k+l+p+q = 𝑺+Q → A k l p q ≠ 0 → height q ≤ H) :
    Duet.second (exceptBack (𝑺+Q) A) ≤ headLoss C H ρ h * Slice.radial (𝑺+Q) f A := by
  have hr := Slice.main m.low m.steps m.wide m.thick m.grid (m.cluster hs) hq
    (fun k l p q ht he => show p ∈ near 𝑺 ρ from
      mem_filter.mpr ⟨mem_univ _,(hs k l p q ht he).2.2.2⟩) (near_area m.rho m.fits _)
  have ht := total_le (Q:=𝑺+Q) (A:=A) (f:=f) m.low fun k l p q hu ha => (hs k l p q hu ha).1
  have he := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 144*ρ^2)
  refine hr.trans ((add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) le_rfl).trans_eq ?_)
  unfold headLoss;ring

theorem Grid.extra (hs : shape Q h D C ρ f A) :
    Duet.second (Slice.small (𝑺+Q) A) ≤ sideLoss C ρ h * Slice.radial (𝑺+Q) f A := by
  have hr := Slice.extra m.low m.unit m.steps m.wide (m.cluster hs)
    (fun k l p q ht he => show p ∈ near 𝑺 ρ from
      mem_filter.mpr ⟨mem_univ _,(hs k l p q ht he).2.2.2⟩) (near_area m.rho m.fits _)
  have ht := total_le (Q:=𝑺+Q) (A:=A) (f:=f) m.low fun k l p q hu ha => (hs k l p q hu ha).1
  have he := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 144*ρ^2)
  refine hr.trans ((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left he
    (by norm_num)) le_rfl) (by norm_num)).trans_eq ?_)
  unfold sideLoss;ring

theorem Grid.side_nonneg : 0 ≤ sideLoss C ρ h := by
  have he := log_nonneg ((one_le_div m.low).mpr m.unit)
  unfold sideLoss;positivity

end ArcFill
end Moat
