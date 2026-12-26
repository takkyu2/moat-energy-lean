module

public import Moat.ShellBend
public import Moat.ShellRows
public import Moat.ShellContour

/-! # Normalization of the pair and its scattering law on one window
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LogShell

open Moat.Weave Moat.Duet
variable {B N : ℕ} [NeZero B] {Q p q k : Site B} {A T : Kernel B}
    {f b : Site B → ℝ} {P H w x y t a d E : ℝ}

open Scatter Atlas
variable {r K δ C ε U h D L M I W : ℝ}

local notation "Ω" => Duet.tip B
local notation "πₛ" => prob (B:=B) C U h D
local notation "Tₛ" => Weave.kernel Ω t b f πₛ

open Tube Contour
variable {β : ℝ}

def floorSum (δ U w : ℝ) (N : ℕ) (t : ℝ) (A : Kernel B) (p : Site B) :=
  (N * Weave.dispersion p + t^2 * Weave.rate (Duet.tip B) p A) * Scatter.weight δ U w p

theorem tune (s : Scatter.Range B r K δ C ε U h D)
    (hr : 1/2 ≤ r) (hK : r*π ≤ ∫ z in Atlas.cut K, Atlas.profile z)
    (hL : r*L ≤ 2*log (r^2*D/h)) (hl : 4*π ≤ r^4*L)
    (hw : 0 < w) (ht : t^2 = N*L*w^2) (hp : Scatter.weight δ U w p ≠ 0) :
    floorSum δ U w N t πₛ p ≤ N*w^2/r^4 := by
  have hs := support hp
  have hj := s.axis.trans_le hs.1
  have h₁ := s.rate_inner hr hK hs hL hl
  have h₀ := s.rho
  have hl' : 0 < L := pos_of_mul_pos_right ((by positivity : 0 < 4*π).trans_le hl)
    (by positivity : 0 ≤ r^4)
  have h₂ : t^2 * Weave.rate Ω p πₛ ≤ (N:ℝ)/r^4 * (w^2 * (4*π*jac p)) := by
    refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans_eq ?_
    rw [ht];field_simp
  have h₃ : (N:ℝ) ≤ N/r^4 :=
    le_div_iff₀ (by positivity) |>.mpr
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ h₀.le s.small.le))
  rw [floorSum,Scatter.weight,ite_eq_left hs,Weave.dispersion,←mul_div_assoc,div_le_iff₀
    (by positivity : 0 < Duet.band p^2+w^2*(4*π*jac p))]
  refine (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)) h₂) (sq_nonneg w)).trans_eq ?_
  ring

theorem tune_sum (s : Scatter.Range B r K δ C ε U h D)
    (hr : 1/2 ≤ r) (hK : r*π ≤ ∫ z in Atlas.cut K, Atlas.profile z)
    (hL : r*L ≤ 2*log (r^2*D/h)) (hl : 4*π ≤ r^4*L)
    (hw : 0 < w) (ht : t^2 = N*L*w^2) (hi : 0 < I)
    (hv : volume B * (w*I) ≤ ∑ p : Site B, Scatter.weight δ U w p) :
    volume B * (∑ p, (N * Weave.dispersion p + t^2 * Weave.rate Ω p πₛ) *
      (scaled t (Scatter.weight δ U w) p)^2) ≤ t^4 * (N*w^2/r^4) / (w*I) :=
  scaled_estimate (positive δ U w) (fun p hp => tune s hr hK hL hl hw ht hp)
    (by positivity) (mul_pos hw hi) hv t

theorem column_tip (s : Scatter.Range B r K δ C ε U h D) (ht : 0 ≤ t)
    (hf : ∀ p, 0 ≤ f p) (hs : ∑ p, f p = t^2)
    (hz : ∀ p, f p ≠ 0 → volume B ≤ total C U h D p)
    (k : Site B) :
    col (assign t f πₛ) k ≤ (4/h^2/volume B)*t^3 := by
  have hv := volume_pos B
  have hh := s.hpos
  have he (p) : assign t f πₛ p k ≤ (t*f p)*(4/h^2/volume B) := by
    by_cases hn : f p = 0
    · simp [assign,hn]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ht (hf p))
    by_cases hp : πₛ p k = 0
    · rw [hp];positivity
    rw [le_div_iff₀ hv,le_div_iff₀ (by positivity : 0 < h^2),mul_comm _ (volume B)]
    have hu := pow_le_pow_left₀ hh.le (Scatter.Range.horiz_bound hp) 2
    rw [sq_abs] at hu
    exact (mul_le_mul_of_nonneg_left hu (mul_nonneg hv.le (prob_nonneg ..))).trans
      (s.point (hz p hn) hp)
  refine (sum_le_sum fun p _ => he p).trans_eq ?_
  rw [←sum_mul,←mul_sum,hs];ring

end LogShell
end Moat
