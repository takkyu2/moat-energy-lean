module

public import Moat.HyssopPoint

/-! # Summing amplitude errors on a disk of pair momenta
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

local notation "𝑰" => (ideal z.w n φ Y)
local notation "𝒇" => (displacement 𝒳 8 z.w φ)
local notation "𝒔" => (screen 𝒳 8 𝑩 𝑼)
local notation "𝒅" => (Hyssop.weight z.w φ)
local notation "𝒈" => (Hyssop.gate z C φ)
local notation "𝒓" => (Tansy.view 𝒳 Z 8 T)
local notation "𝖓" => ((4*n:ℝ):ℂ)
local notation "𝖒" => ((2*n:ℝ):ℂ)

open Moat.PairLog
variable {U V : Site L → Site L → E} {f : Site L → ℝ}
local notation "𝕄" => (PairLog.contact 1)

omit [InnerProductSpace ℂ E] in
theorem disk (hw : 0 < w) (hn : 0 < n) (hc : 0 < C)
    (hu : 8*(C*w) ≤ 1/2) (hl : 1 ≤ 8*(C*w)*L) (hb : 0 ≤ b)
    (hu' : ∀ P q, U P q ≠ 0 → gap P 0 ≤ 8*(C*w))
    (hp : ∀ P q, (4*n)^2 * ‖U P q‖^2 ≤ f (P+q)) (hf : ∑ ζ, f ζ ≤ b*(n*𝑉)) :
    𝕄 U ≤ (288*C^2*b)*(w*(w/n*𝑉)) := by
  have hv := volume_pos L
  have hP : ∀ P ∈ (univ : Finset (Site L)), P ∉ Aperture.disk L (8*(C*w)) →
      ∑ q, 1*‖U P q‖^2 = 0 := by
    intro P _ h
    refine sum_eq_zero fun q _ => ?_
    have hu₁ : U P q = 0 := Classical.byContradiction fun hn =>
      h (mem_filter.mpr ⟨mem_univ _,hu' _ _ hn⟩)
    simp [hu₁]
  have hh (P : Site L) : ∑ q, 1*‖U P q‖^2 ≤ b*(n*𝑉)/(4*n)^2 := by
    simp only [one_mul,le_div_iff₀' (by positivity : 0 < (4*n)^2),mul_sum]
    refine (sum_le_sum fun q _ => hp P q).trans ?_
    exact (Equiv.sum_comp (Equiv.addLeft P) f).trans_le hf
  rw [contact,sum_comm,←sum_subset (subset_univ _) hP]
  have he := sum_le_sum (s:=Aperture.disk L (8*(C*w))) (fun P _ => hh P)
  rw [sum_const,nsmul_eq_mul] at he
  refine (mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_right (Aperture.disk_card (by positivity) hu hl)
      (by positivity))) (by positivity : 0 ≤ 2/𝑉)).trans_eq ?_
  field_simp
  ring

omit [InnerProductSpace ℂ E] in
theorem plus (U V : Site L → Site L → E) : 𝕄 U ≤ 2*(𝕄 V + 𝕄 (U-V)) := by
  have hv := volume_pos L
  unfold contact
  rw [←mul_add,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [one_mul,←sum_add_distrib,mul_sum]
  refine sum_le_sum fun q _ => sum_le_sum fun P _ => ?_
  simpa only [add_sub_cancel,Pi.sub_apply] using Coral.sq_add (V P q) (U P q-V P q)

end Hyssop
end Moat
