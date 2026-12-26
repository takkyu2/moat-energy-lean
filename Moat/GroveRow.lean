module

public import Moat.GroveFactor
public import Moat.TrayTariff
public import Moat.CompassCoarse

/-! # Uniform row cost of the two-body annular correction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Grove

open Moat.Skein Moat.Chords Moat.Atlas Moat.Tray
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]
  {x y z v : Index L} {n : ℕ} {a b d t B C D σ α η R e : ℝ}
  {P k p q : Site L} {ρ : Index L → Site L}
local notation "𝑉" => volume L
local notation "𝒮" => (fun x : Index L => pairSq (first x) (kp x))
local notation "𝜂" => (e*α/10^9)

open Moat.Shear Moat.Compass
local notation "𝒜" => (fun P : Site L => ∃ o k l, Arc α (e*α/10^9) σ o P k l)

omit [NeZero L] in
theorem two_le (hs : 0 < σ) (hq : height q ≤ σ) (k p : Site L) :
    inverse σ k p ≤ 2*PairLog.propagator σ k p q := by
  have ht : 0 < max (σ^2) (pairSq k p) := lt_of_lt_of_le (by positivity) (le_max_left ..)
  have hu : 0 < max (σ^2) (PairLog.sumSq k p q) :=
    lt_of_lt_of_le (by positivity) (le_max_left ..)
  rw [inverse,PairLog.propagator,←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ ht hu,one_mul]
  have h₁ : σ^2 ≤ max (σ^2) (pairSq k p) := le_max_left ..
  have h₂ : pairSq k p ≤ max (σ^2) (pairSq k p) := le_max_right ..
  apply max_le (by linarith)
  change pairSq k p + height q^2 ≤ _
  linarith only [h₁,h₂,pow_le_pow_left₀ (height_nonneg q) hq 2]

structure Mesh (L n : ℕ) (d e α t R σ : ℝ) : Prop where
  grid : Compass.Grid L (α) (e*α/10^9) (t+4*n*step L) R σ
  pos : 0 < σ
  small : σ ≤ 1
  margin : 10^16*σ ≤ α^2
  angle : α ≤ 1
  cost : 0 ≤ e
  unit : e ≤ 1
  logs : e*log (1/σ) ≤ 1
  mesh : step L ≤ e*σ
  points : 1 ≤ σ*L
  step_pos : 0 < d
  step_le : step L ≤ d
  gain : step L/d ≤ σ
  range : 32*n*step L ≤ σ

theorem row (h : Mesh L n d e α t R σ) (ha : 𝒜 P) :
    ∑ p, inverse σ (P-p) p ≤ 2*Tray.rate α σ σ*𝑉 := by
  obtain ⟨o,k,l,he⟩ := ha
  have hh := he.1.trans (mul_le_of_le_one_left h.pos.le h.grid.unit)
  have hq := raw_row h.pos h.small h.cost h.unit h.logs h.mesh h.points h.grid.angle
    le_rfl h.margin hh ⟨o,k,l,he⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (by norm_num))
  rw [mul_sum]
  exact sum_le_sum fun p _ => two_le h.pos hh _ _

def budget (n : ℕ) (α σ B : ℝ) := premium n*B*(2*Tray.rate α σ σ)

theorem price (h : Mesh L n d e α t R σ) (hb : 0 ≤ B) (P : Site L) :
    ∑ p : Site L, ∑ _q : Site L,
      (if 𝒜 P then premium n*B/𝑉^2 * inverse σ (P-p) p else 0)
      ≤ budget n α σ B := by
  have hp := premium_pos n
  have hr := rate_pos h.grid.angle h.angle h.pos h.small σ
  have hv := volume_pos L
  by_cases ha : 𝒜 P
  · simp only [ite_eq_left ha,sum_const,card_univ,nsmul_eq_mul,card_site,Nat.cast_pow,
      ←mul_sum]
    change 𝑉*(premium n*B/𝑉^2*(∑ p, inverse σ (P-p) p)) ≤ _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (row h ha)
      (by positivity : 0 ≤ premium n*B/𝑉^2)) hv.le).trans_eq ?_
    unfold budget
    field_simp
  simp only [ite_eq_right ha,sum_const_zero,budget]
  positivity

end Grove
end Moat
