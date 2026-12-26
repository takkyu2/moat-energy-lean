module

public import Moat.YuccaTriple
public import Moat.FringeCut
public import Moat.CottonError
public import Moat.HempIdeal

/-! # Quantifying the unweighted response of the signed trimer correction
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

open Moat.PairLog
variable {w n b e : ℝ}
local notation "𝓦" => (w*𝑽^2*(n*𝑽))
local notation "𝓥" => (𝑽^2*(w/n*𝑽))
local notation "𝖆" => ((4*n:ℝ):ℂ)

omit [InnerProductSpace ℂ E] in
theorem unweight (hσ : 0 < σ) (ht : σ ≤ t)
    (hs : ∀ k u v, F k u v ≠ 0 → Cotton.strip t k u ∧ height v ≤ t) :
    Lotus.mass F ≤ 3*t^2*Fennel.bill σ F := by
  simp only [Lotus.mass,Lotus.cost,one_mul,Fennel.bill,PairLog.total,mul_sum]
  refine sum_le_sum fun k _ => sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  by_cases hz : F k u v = 0
  · simp [hz]
  obtain ⟨⟨hk,hu⟩,hv⟩ := hs k u v hz
  have hb : max (σ^2) (sumSq k u v) ≤ 3*t^2 := by
    refine max_le ?_ ?_
    · linarith only [pow_le_pow_left₀ hσ.le ht 2,sq_nonneg t]
    unfold sumSq
    linarith only [pow_le_pow_left₀ (height_nonneg _) hk 2,
      pow_le_pow_left₀ (height_nonneg _) hu 2,pow_le_pow_left₀ (height_nonneg _) hv 2]
  rw [←mul_assoc,propagator,←div_eq_mul_inv]
  exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_div
    ((sq_pos_of_pos hσ).trans_le (le_max_left ..))).mpr hb)

theorem dilate (n : ℝ) (F : 𝑲 → 𝑲 → 𝑲 → E) :
    Lotus.mass (((4*n:ℝ):ℂ) • F) = (4*n)^2*Lotus.mass F := by
  simp only [Lotus.mass,Lotus.cost,one_mul,Pi.smul_apply,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,mul_sum]

def tariff (t e b : ℝ) := 27/2*e+3*t^2*b/8

theorem spent (hn : 0 < n) (hσ : 0 < σ) (hσ' : σ ≤ 3) (ht : σ ≤ t)
    (hs : ∀ k u v, G k u v ≠ 0 → Cotton.strip t k u ∧ height v ≤ t)
    (hb : Fennel.bill σ G ≤ b*𝓦)
    (he : Fennel.bill σ (𝖆 • F-G) ≤ 4*e*𝓦) :
    Lotus.mass F ≤ tariff t e b * 𝓥 := by
  have hu := unweight (F:=𝖆 • F-G) hσ hσ' fun k u v _ =>
    ⟨⟨Fringe.below k,Fringe.below u⟩,Fringe.below v⟩
  have hv := unweight hσ ht hs
  have h := Lotus.add (𝖆 • F-G) G
  rw [sub_add_cancel,dilate] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < 4*n by positivity))
  refine h.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
      zero_le_two)
    (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hb (by positivity)))
      zero_le_two)).trans_eq ?_)
  unfold tariff
  field_simp
  ring

end Yucca
end Moat
