module

public import Moat.LadderFee

/-! # Radial truncation inside one angular annulus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ladder
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan

variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}


def count (ψ : Wave (Site L)) (h τ : ℝ) := √(fund ψ h (Prism.zone L τ))

theorem count_pos (ψ : Wave (Site L)) (h τ : ℝ) : 0 ≤ count ψ h τ := sqrt_nonneg _

theorem count_le {rep : Repulsion} (hψ : State rep N ψ) (hh : 0 < h)
    (he : kinetic ψ ≤ h^2*N) (τ : ℝ) : count ψ h τ ≤ 4*√N :=
  (budget_mono ψ h (subset_univ (Prism.zone L τ))).trans (Spoke.total hψ hh he le_rfl)

def Local (τ : ℝ) (f : Site L → ℝ) :=
  Supported τ f ∧ ∀ k, f k ≠ 0 → k ∈ Prism.zone L τ

theorem local_band (ht : 0 < τ) : Local τ (Fan.band (L:=L) τ) := by
  refine ⟨band_support ht,fun k hk => mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩ <;>
    linarith only [ht,band_active ht hk]

theorem local_mate (ht : 0 < τ) (d : ℝ) : Local τ (Fan.mate (L:=L) d τ) :=
  ⟨mate_support d τ,fun k hk => mem_filter.mpr ⟨mem_univ _,(mate_active hk).1,
    by linarith only [(mate_active hk).2,ht]⟩⟩

theorem Local.restrict (hf : Local τ f) (S : Finset (Site L)) :
    cut S f = cut (S ∩ Prism.zone L τ) f := by
  funext k
  by_cases hk : k ∈ Prism.zone L τ
  · simp [cut,hk]
  have he : f k = 0 := by_contra fun hn => hk (hf.2 _ hn)
  simp [cut,hk,he]

theorem Local.mass (hf : Local τ f) (ψ : Wave (Site L)) (h : ℝ) (S : Finset (Site L)) :
    √(Spectral.mass ψ (cut S f)) ≤ count ψ h τ := by
  rw [hf.restrict S]
  refine (sqrt_le_sqrt (Relay.cap ψ _ f (a:=1) (fun k _ => ?_))).trans ?_
  · exact (abs_of_nonneg (hf.1.1 k).1).trans_le (hf.1.1 k).2
  rw [one_pow,one_mul]
  exact (Prism.budget ψ h _).trans (budget_mono ψ h inter_subset_right)

theorem tail (ψ : Wave (Site L))
    (hh : 0 < h) (ht : 0 < t) (S : Finset (Site L)) :
    √(occ ψ ((S \ shell L t) ∩ Prism.zone L τ)) ≤ h*count ψ h τ/t := by
  rw [le_div_iff₀' ht]
  exact (Prism.tail ψ hh ht (fun _ hk => (mem_sdiff.mp (mem_inter.mp hk).1).2)).trans
    (mul_le_mul_of_nonneg_left (budget_mono ψ h inter_subset_right) hh.le)

theorem Local.drop (hf : Local τ f) (ψ : Wave (Site L)) (hh : 0 < h)
    (ht : 0 < t) (htv : t ≤ v) :
    √(Spectral.mass ψ (cut (shell L v) f-cut (shell L t) f)) ≤ h*count ψ h τ/t := by
  rw [Relay.step_mask L f htv,hf.restrict]
  refine (sqrt_le_sqrt (Relay.cap ψ _ f (a:=1) (fun k _ => ?_))).trans ?_
  · exact (abs_of_nonneg (hf.1.1 k).1).trans_le (hf.1.1 k).2
  rw [one_pow,one_mul]
  exact tail ψ hh ht _

end Ladder
end Moat
