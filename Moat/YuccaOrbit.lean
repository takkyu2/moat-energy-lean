module

public import Moat.SeaweedFit
public import Moat.LotusNorm
public import Moat.GinkgoMultiplicity

/-! # A uniform bound for the shifted twelve placements
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Yucca
open Moat.Chords Moat.Spectral
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {σ r a t H : ℝ} {F U G : Site L → Site L → Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
set_option maxHeartbeats 800000

open Moat.Ginkgo
open Moat.Verbena (shiftT fourSum Four)
local notation "𝑨" => (fun (_ _ : 𝑲) => (1:ℝ))

omit [InnerProductSpace ℂ E] in
theorem turns_bound (B : Four L E) :
    total (Ginkgo.mass (turns B)) ≤ 16*total (Ginkgo.mass B) := by
  calc
    _ ≤ 4*total (turns (Ginkgo.mass B)) := by
      simp only [total,mul_sum]
      refine sum_le_sum fun k _ => sum_le_sum fun u _ => sum_le_sum fun l _ =>
        sum_le_sum fun v _ => ?_
      have h := turn_count (f:=fun _ => 1) (B:=B) (fun _ => zero_le_one)
        (fun _ _ _ _ _ => rfl) k u l v
      norm_num [count] at h
      exact h
    _ = _ := by rw [turn_sum];ring

omit [InnerProductSpace ℂ E] in
theorem orbit_bound (B : Four L E) :
    total (Ginkgo.mass (orbit B)) ≤ 144*total (Ginkgo.mass B) := by
  have h : total (Ginkgo.mass (Ginkgo.inside B)) ≤ 3*total (Ginkgo.inside (Ginkgo.mass B)) := by
    simp only [total,mul_sum]
    refine sum_le_sum fun k _ => sum_le_sum fun u _ => sum_le_sum fun l _ =>
      sum_le_sum fun v _ => ?_
    have hi := in_count (f:=fun _ => 1) (B:=B) (fun _ => zero_le_one)
      (fun _ _ _ _ _ => rfl) k u l v
    norm_num [Ginkgo.rest] at hi
    exact hi
  rw [in_sum] at h
  unfold orbit
  linarith only [turns_bound (Ginkgo.inside B),h]

theorem channel (U : 𝑲 → 𝑲 → 𝑲 → E) :
    total (Ginkgo.mass (send 𝑨 U)) = 𝑽*Lotus.mass U := by
  simp only [total,Lotus.mass,Lotus.cost,one_mul,mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun u _ => ?_
  rw [←mul_sum]
  have hh (l : 𝑲) : ∑ v, Ginkgo.mass (send 𝑨 U) k u l v = ∑ P, ‖U k u P‖^2 := by
    simp only [Ginkgo.mass,send,Complex.ofReal_one,one_smul]
    exact Equiv.sum_comp (Equiv.addLeft l) (fun P => ‖U k u P‖^2)
  simp only [hh,sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow,volume]

theorem raw (hσ : 0 < σ) (B : Four L E) :
    9*𝑽^3*fourSum (shiftT (-coeff σ B)) ≤ total (Ginkgo.mass (orbit B)) := by
  simp only [fourSum,total,mul_sum]
  refine sum_le_sum fun k _ => sum_le_sum fun u _ => sum_le_sum fun l _ =>
    sum_le_sum fun v _ => ?_
  have h₀ := prop_pos hσ k u l v
  have hs : height k^2 ≤ square k u l v := by
    unfold square
    linarith only [sq_nonneg (height u),sq_nonneg (height l),sq_nonneg (height v)]
  have hp := (mul_le_mul_of_nonneg_right hs h₀.le).trans (left hσ k u l v)
  have hv := volume_pos L
  simp only [shiftT,Pi.neg_apply,norm_smul,norm_neg,coeff,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,Ginkgo.mass]
  have hg : g (momentum k)^2 = height k^2 := (sq_abs _).symm
  rw [div_pow,hg,show (3*(L:ℝ)*𝑽)^2 = 9*𝑽^3 by unfold volume;ring]
  calc
    _ = (height k^2*prop σ k u l v)^2*‖orbit B k u l v‖^2 := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) hp)

theorem quartet (hσ : 0 < σ) (U : 𝑲 → 𝑲 → 𝑲 → E) :
    𝑽^2*fourSum (shiftT (-coeff σ (send 𝑨 U))) ≤ 16*Lotus.mass U := by
  have h := (raw hσ (send 𝑨 U)).trans (orbit_bound _)
  rw [channel] at h
  apply le_of_mul_le_mul_left _ (volume_pos L)
  linarith only [h]

end Yucca
end Moat
