module

public import Moat.FringeLedger

/-! # The ratio tail and the cross term from the lower endpoint
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fringe
open Moat.Chords Moat.Mirror Moat.Spectral
variable {L N : ℕ} [NeZero L] {k q p : Site L} {Z S R : Finset (Site L)}
    {x z α t u a b r d A M C : ℝ} {ψ : Wave (Site L)} {f g : Site L → ℝ}

variable {K : Square L} {β ε δ ρ : ℝ}


open Moat.Belt

theorem ratio (h : estimate ψ a C K) (hC : 0 ≤ C)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (hρ : 1 ≤ ρ) (ha : a*ρ ≤ δ) (N : ℕ) (β : ℝ) :
    bill K (tail N ε δ β ρ) ^ 2 ≤ 9*C*(N/ρ) * kinetic ψ := by
  have hr := zero_lt_one.trans_le hρ
  have hv (i : Fin N) : 0 ≤ ρ⁻¹ ∧ ρ⁻¹ ≤ 1 ∧ a ≤ 3*pay ε δ i * ρ⁻¹ := by
    refine ⟨by positivity,inv_le_one_of_one_le₀ hρ,?_⟩
    rw [←div_eq_mul_inv,le_div_iff₀ hr]
    linarith only [ha,pay_min he he' hd i,hd]
  have hh := series h hC (m:=slot (N:=N) ε δ β) (nonneg he hd β) (limited hd hd' N ε β)
    (c:=fun i => pay ε δ i) (fun i => positive he hd _)
    (fun i k hk => ⟨(active he hd hd' hk).1,broad he he' hd hd' hk⟩)
    (small_good he hd hd' β ρ) (v:=fun i => ρ⁻¹) hv
    (fun i q hq => by rw [←div_eq_mul_inv];exact (small_live he he' hd hd' hρ hq).le)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←div_eq_mul_inv] at hh
  exact hh

theorem geometric (he : 0 < ε) (N : ℕ) :
    ∑ i : Fin N, ((1+ε)⁻¹)^i.val ≤ (1+ε)/ε := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((1+ε)⁻¹)^i)]
  let r := (1+ε)⁻¹
  have ht : 0 < r := by unfold r;positivity
  have hr : r*(1+ε) = 1 := inv_mul_cancel₀ (by positivity)
  have hh := mul_le_mul_of_nonneg_right (pow_nonneg ht.le N) (show 0 ≤ 1+ε by positivity)
  rw [le_div_iff₀ he]
  have hx := congrArg (fun x : ℝ => x*(1+ε)) (geom_sum_mul r N)
  change (∑ i ∈ range N, r^i) * _ ≤ _
  linarith only [hx,hh,congrArg (fun x : ℝ => (∑ i ∈ range N, r^i)*x) hr]

theorem cross (h : estimate ψ a C K) (hC : 0 ≤ C)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (ha : a ≤ δ) (hg : ∀ q, 0 ≤ g q ∧ g q ≤ 1)
    (hl : ∀ q, g q ≠ 0 → height q ≤ 3*pay ε δ 0) (N : ℕ) (β : ℝ) :
    bill K (rank (total N ε δ β) g) ^ 2 ≤ 9*C*((1+ε)/ε) * kinetic ψ := by
  have hs (i : Fin N) : 3 * pay ε δ i * ((1+ε)⁻¹)^i.val = 3 * pay ε δ 0 := by
    rw [Belt.pay,Belt.pay,pow_zero,inv_pow]
    field_simp
  have hv (i : Fin N) : 0 ≤ ((1+ε)⁻¹)^i.val ∧ ((1+ε)⁻¹)^i.val ≤ 1 ∧
      a ≤ 3 * pay ε δ i * ((1+ε)⁻¹)^i.val := by
    rw [hs]
    exact ⟨by positivity,pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith)),
      by linarith only [ha,pay_min he he' hd 0,hd]⟩
  have hh := series h hC (m:=slot (N:=N) ε δ β) (nonneg he hd β) (limited hd hd' N ε β)
    (c:=fun i => pay ε δ i) (fun i => positive he hd _)
    (fun i k hk => ⟨(active he hd hd' hk).1,broad he he' hd hd' hk⟩)
    (n:=fun _ => g) (fun _ => hg) (v:=fun i => ((1+ε)⁻¹)^i.val) hv
    (fun i q hq => by rw [hs];exact hl q hq)
  have hE := kinetic_nonneg ψ
  have hp : rank (total N ε δ β) g = pieces (slot (N:=N) ε δ β) (fun _ => g) := by
    funext k q
    simp only [rank,total,pieces,sum_mul]
  rw [hp]
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (geometric he N) (by positivity)) hE)

end Fringe
end Moat
