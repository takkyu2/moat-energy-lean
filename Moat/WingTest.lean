module

public import Moat.Wing

/-! # Cost of a single record for the horizontal tips
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Across
open Moat.Chords Moat.Side
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {d t r u v : ℝ}


open Moat.Dual Moat.Spectral Moat.Record
variable {N : ℕ} {ψ : Wave (Site L)} {T : Tag L} {a b h q : ℝ}
    {f g : Site L → ℝ}

variable {δ : ℝ}


def escaped (ψ : Wave (Site L)) (N : ℕ) (δ r : ℝ) :=
  (N:ℝ) - occ ψ (edges L (16*δ^2) r)

theorem escaped_nonneg (hψ : State .hard N ψ) (δ r : ℝ) :
    0 ≤ escaped ψ N δ r := sub_nonneg.mpr (occ_le hψ _)

theorem one_record (hψ : State .hard N ψ)
    (hδ : 0 < δ) (hd : 32*δ ≤ d) (hd' : d ≤ 1/8000)
    (hr : 0 < r) (hrt : r ≤ 16*δ^2) (hrh : r ≤ h) (hhd : h ≤ d)
    (hL : 1 ≤ r*L) (hn : (N:ℝ) ≤ r*volume L)
    (ha : 1000000*d*h*volume L ≤ N) (hb : 1 ≤ b) (hbr : r ≤ b^2*d*h) :
    ∃ T U : Tag L, Solo T ∧ Solo U ∧
      Spectral.mass ψ (innerCut L d h) ≤ (N:ℝ)/16 + 72*cost ψ r +
        6*√(escaped ψ N δ r * (5*N)) +
        4*|P ψ T (innerCut L (8*d) r) (outerCut L (8*d) r)| +
        16*b*|P ψ U (innerCut L d h) (outerCut L d r)| := by
  have hv := volume_pos L
  have hx : 0 < d := by linarith
  have hh := hr.trans_le hrh
  have hi := inner_area hx (by linarith) hh hhd
    (hL.trans (mul_le_mul_of_nonneg_right hrh (Nat.cast_nonneg _)))
  have hf := inner_area (by positivity : 0 < 8*d) (by linarith) hr (by linarith) hL
  have hg := outer_area d hr hL
  have he := mul_le_mul_of_nonneg_right hbr hv.le
  obtain ⟨T,U,hT,hU,ht⟩ := reduction hψ (apart_cut hx h r)
    (show 0 < 96*d*h by positivity) (by linarith only [hi]) hb
    (by linarith only [hg,he,show 0 < r*volume L by positivity]) hr
    (by linarith) hL hn (Across.partition L d r) (outerCut L (8*d) r)
  refine ⟨T,U,hT,hU,?_⟩
  have h₀ := inner_unit L d h
  have h₁ := inner_unit L (8*d) r
  have h₂ := outer_unit L d r
  have h₃ := outer_unit L (8*d) r
  have h₄ : Spectral.mass ψ (innerCut L (8*d) r-innerCut L d h) ≤ escaped ψ N δ r :=
    le_sub_iff_add_le.mpr <| charge_complement hψ h₁ h₀ (fun _ hk =>
      (rim_zero hδ hd hd' hrt hrh hk).1)
  have h₅ : Spectral.mass ψ (outerCut L d r-outerCut L (8*d) r) ≤ escaped ψ N δ r :=
    le_sub_iff_add_le.mpr <| charge_complement hψ h₂ h₃ (fun _ hk =>
      (rim_zero hδ hd hd' hrt hrh hk).2)
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrh hx.le) hv.le
  have h₆ : 2*area (innerCut L (8*d) r+innerCut L d h) +
      Spectral.mass ψ (innerCut L (8*d) r+innerCut L d h) ≤ 5*N := by
    linarith only [ha,hi,hf,hh',area_plus (innerCut L (8*d) r) (innerCut L d h),
      mass_plus ψ (innerCut L (8*d) r) (innerCut L d h),h₀.mass_le hψ,h₁.mass_le hψ,
      show 0 < d*h*volume L by positivity]
  have h₇ : 2*area (innerCut L (8*d) r)+Spectral.mass ψ (innerCut L (8*d) r) ≤ 5*N := by
    linarith only [ha,hf,hh',h₁.mass_le hψ,show 0 < d*h*volume L by positivity]
  have he' := escaped_nonneg hψ δ r
  have hs₁ := sqrt_le_sqrt (mul_le_mul h₄ h₆ (add_nonneg
    (mul_nonneg (by norm_num) (area_nonneg _)) (Spectral.mass_nonneg ..)) he')
  have hs₂ := sqrt_le_sqrt (mul_le_mul h₅ h₇ (add_nonneg
    (mul_nonneg (by norm_num) (area_nonneg _)) (Spectral.mass_nonneg ..)) he')
  linarith only [ht,hs₁,hs₂,h₂.mass_le hψ,ha,show 0 < d*h*volume L by positivity]

end Across
end Moat
