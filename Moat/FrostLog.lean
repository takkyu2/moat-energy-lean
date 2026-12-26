module

public import Moat.FrostWidths

/-! # The high-pair price has only one logarithm
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Frost
open Moat.Chords Moat.Spectral Moat.Ladder
variable {L N j n : ℕ} [NeZero L] {I : Type} [Fintype I] {S : Finset (Site L)}
    {ψ : Wave (Site L)} {o : Bool}
    {θ τ r w σ α ν t D ρ a b B h d G K δ u e R y h₀ : ℝ}
local notation "𝑉" => volume L
local notation "𝑃" => (√τ*√t)
local notation "𝑄" => ((w+ν)*D)
local notation "𝑇" => (ν*𝑉)
local notation "𝑭" => (h*𝑇*𝑄)
local notation "𝑹" => (r*√r*(r+ν))

def constant (σ : ℝ) :=
  Tray.premium 6*(4^6*(1*1))*(2*((4/π+16*10^70)*(1+log (1/σ))))

def requirement (σ : ℝ) := 4*(2+24*4^6)*constant σ

theorem log_rate (hs : 0 < σ) (hs' : σ ≤ τ/4) (_ht : τ ≤ 1) :
    Tray.rate (τ/4) σ σ ≤ ((4/π+16*10^70)*(1+log (1/σ)))/τ := by
  have ht' : 0 < τ := by linarith
  have ha : 0 < τ/4 := hs.trans_le hs'
  have h₁ : log (1/(τ/4)) ≤ log (1/σ) :=
    log_le_log (by positivity) (one_div_le_one_div_of_le hs hs')
  rw [Tray.rate,show (σ+σ)/σ=2 by field_simp;ring,le_div_iff₀ ht']
  have he : (log (1/σ)/(π*(τ/4))+10^70/(τ/4)*((2:ℝ)^2*(1+log (1/(τ/4)))))*τ =
      4/π*log (1/σ)+16*10^70*(1+log (1/(τ/4))) := by field_simp;ring
  rw [he]
  linarith only [h₁,show 0 ≤ 4/π by positivity]

theorem log_cost (hs : 0 < σ) (hs' : σ ≤ τ/4) (ht : τ ≤ 1) :
    0 ≤ Grove.cost (τ/4) σ ∧ Grove.cost (τ/4) σ ≤ constant σ/τ := by
  have hp := Tray.premium_pos 6
  unfold Grove.cost Grove.budget constant
  constructor
  · have := Tray.rate_pos (hs.trans_le hs') (by linarith) hs (by linarith) σ
    positivity
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (log_rate hs hs' ht) (by norm_num : (0:ℝ) ≤ 2)) (by positivity)) ?_
  exact le_of_eq (by ring)

theorem high (hs : 0 < σ) (hs' : σ ≤ τ/4) (ht : τ ≤ 1)
    (hρ : 1 < ρ) (hρ' : ρ ≤ 2) (hk : 0 < K) (hc : requirement σ ≤ K^2)
    (hl : (102*d*L)^2*occ ψ (univ \ S) ≤ 𝑉) :
    2*√(Grove.normCost ρ (Grove.cost (τ/4) σ) 1 d S ψ) ≤ K*√(𝑉/τ) := by
  obtain ⟨h₁,h₂⟩ := log_cost hs hs' ht
  have hv := volume_pos L
  have hp : 0 < ρ := zero_lt_one.trans hρ
  have hτ : 0 < τ := by linarith
  let B := Grove.cost (τ/4) σ
  have he : Grove.normCost ρ B 1 d S ψ ≤
      2*(B*𝑉)+6*2^2*(4^6*B*𝑉) := by
    unfold Grove.normCost
    have hb : 0 ≤ B := h₁
    simp only [one_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right hρ' (by positivity)) ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
      (show 0 ≤ 4^6*B by positivity)) (by positivity : 0 ≤ 6*ρ^2)).trans ?_
    gcongr
  have hb : 0 ≤ B := h₁
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow K,sq_sqrt (by positivity),mul_pow (2:ℝ)]
  have hn := occ_nonneg ψ (univ \ S)
  rw [sq_sqrt (by unfold Grove.normCost;positivity)]
  unfold requirement at hc
  have hx := mul_le_mul_of_nonneg_right h₂ hv.le
  have hy := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 𝑉/τ)
  unfold B at he
  simp only [div_eq_mul_inv] at hx hy he ⊢
  linarith only [hx,hy,he]

end Frost
end Moat
