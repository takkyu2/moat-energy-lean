module

public import Moat.CoralLow

/-! # Local averaging preserves the signed response on both legs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Coral
open Moat.Chords Moat.Shear Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k p P q : Site L}
    {w t r η θ α B a b x y u v d δ : ℝ}
local notation "𝑉" => volume L
local notation "𝒔" => Chords.s (L:=L)
local notation "𝒄" => Chords.c (L:=L)
local notation "𝒈" => Tariff.band (L:=L)


open Moat.Fiber

structure Clouded (μ : Site L → ℝ) (η w : ℝ) : Prop where
  pos : ∀ k, 0 ≤ μ k
  one : ∑ k, μ k = 1
  width : ∀ k, μ k ≠ 0 → gap k 0 ≤ η*w/2

theorem mean {μ : Site L → ℝ} (z : Zone w η α B)
    (hm : Clouded μ η w) (hp : 1 ≤ rad w p)
    (hj : ∀ o, |jac o p-slope| ≤ 8*w*rad w p + 6*η) (o : Bool) :
    |(-w)*Stem.mean μ (Tariff.low α B w) o p - resp price (rad w p)| ≤ 600*η := by
  have he : (-w)*Stem.mean μ (Tariff.low α B w) o p - resp price (rad w p) =
      ∑ q, μ q*((-w)*Tariff.low α B w o (p+q)-resp price (rad w p)) := by
    simp only [Stem.mean,mul_sub,sum_sub_distrib,← sum_mul,hm.one,one_mul,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b:=∑ q, μ q*(600*η)) (sum_le_sum fun q _ => ?_)
    (by rw [←sum_mul,hm.one,one_mul])
  rw [abs_mul,abs_of_nonneg (hm.pos q)]
  by_cases hq : μ q = 0
  · simp [hq]
  apply mul_le_mul_of_nonneg_left _ (hm.pos q)
  apply low z hp hj
  rw [add_comm]
  have hh := gap_shift q 0 p
  rw [zero_add] at hh
  linarith only [hh,hm.width q hq]

theorem range (z : Zone w η α B) (hk : k ∈ arc P η w) (hP : δ*w ≤ gap P 0) :
    tight P k η ∧ 1 ≤ rad w k ∧ rad w k ≤ 2 ∧ rad w k + δ/4 ≤ rad w (P-k) ∧
      gap P 0 ≤ 4*w*rad w (P-k) := by
  obtain ⟨h,h₁,h₂⟩ := (mem_filter.mp hk).2
  have hi := shift z.hη' h
  refine ⟨h,?_,?_,?_,?_⟩
  · rw [rad,le_div_iff₀ z.hw];linarith only [h₂]
  · rw [rad,div_le_iff₀ z.hw];linarith only [h₁]
  · apply le_of_mul_le_mul_left _ z.hw
    linarith only [hi,hP,unscale z.hw k,unscale z.hw (P-k)]
  linarith only [hi,h₂,z.hw,unscale z.hw (P-k)]

end Coral
end Moat
