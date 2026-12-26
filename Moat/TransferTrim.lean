module

public import Moat.TransferSmooth

/-! # Exhaustion of the symmetric region in (MD1)
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Transfer

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open scoped ContDiff
open LZ

def Admissible (b : Point → ℝ) : Prop :=
  ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ domain ∧ ∀ x, b (flip x) = b x

def mask (φ : Point → ℝ) (x : Point) := φ x * φ (flip x)

theorem mask_range {φ : Point → ℝ} (hφ : ∀ x, φ x ∈ Set.Icc (0:ℝ) 1) (x : Point) :
    mask φ x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (hφ x).1 (hφ _).1,
    (mul_le_of_le_one_right (hφ x).1 (hφ _).2).trans (hφ x).2⟩

theorem mask_smooth {φ : Point → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (mask φ) :=
  hφ.mul (hφ.comp flip_smooth)

theorem mask_tsupport (φ : Point → ℝ) : tsupport (mask φ) ⊆ tsupport φ :=
  tsupport_mul_subset_left

theorem mask_limit {φ : ℕ → Point → ℝ} (he : ∀ x ∈ domain, ∀ᶠ n in atTop, φ n x = 1)
    (e : Arc) : ∀ᵐ x ∂fullMeasure, ∀ᶠ n in atTop, mask (φ n) (atArc e x) = 1 := by
  filter_upwards [domain_ae e] with x hx
  filter_upwards [he _ hx,he _ (flip_mem hx)] with n hn hm
  simp only [mask,hn,hm,one_mul]

theorem admissible_trim {φ : Point → ℝ} {d : Momentum → ℝ} (hd : Profile d)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ domain) :
    Admissible (fun x => mask φ x * ideal d x) := by
  have ht := (tsupport_mul_subset_left (f := mask φ) (g := ideal d)).trans (mask_tsupport φ)
  refine ⟨?_,(hc.mul_right (f' := φ ∘ flip)).mul_right,ht.trans hs,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ domain
    · exact (mask_smooth hφ).contDiffAt.mul (smooth_ideal hd hx)
    · have he := notMem_tsupport_iff_eventuallyEq.mp ((show x ∉ tsupport (fun y => mask φ y * ideal d y) from fun h => hx (hs (ht h))))
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq he
  · intro x
    simp only [mask,flip_flip,flip_ideal]
    ring

end Transfer
end Moat
