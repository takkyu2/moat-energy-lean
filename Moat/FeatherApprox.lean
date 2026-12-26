module

public import Moat.FeatherTail

/-! # Smooth compact endpoint profiles with arbitrarily small weighted row errors
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Feather

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L]
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q k : Momentum} {a b c d r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

variable {j i P : Site L} {D v : Momentum} {U : Momentum × ℝ × ℝ}
variable {W : Site L → Site L → ℝ}

variable {d : Momentum → ℝ}

variable {l k p : Site L} {C t₀ δ τ : ℝ}
local notation "𝑺" => Duet.tip L

open Offset

theorem cap {φ : Momentum → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ D, (φ D)^2*(1+‖D‖)*(K D)^2 ≤ C := by
  let F (D : Momentum) := (φ D)^2*(1+‖D‖)*(phaseI/2)^2
  have hf : Continuous F := by unfold F; fun_prop
  have hh : HasCompactSupport F := by unfold F; simp only [sq]; exact hc.mul_right.mul_right.mul_right
  obtain ⟨c,hh⟩ := hh.exists_bound_of_continuous hf
  refine ⟨max 1 c,lt_of_lt_of_le zero_lt_one (le_max_left ..),fun D => ?_⟩
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (K_pos D).le (K_le D) 2)
    (by positivity)).trans ?_
  exact (le_abs_self _).trans ((Real.norm_eq_abs (F D)).symm.trans_le
    ((hh D).trans (le_max_right ..)))

theorem avg_bound (φ g : Momentum → ℝ) (hs : ∀ D, (φ D)^2*(1+‖D‖)*(K D)^2 ≤ C)
    (D : Momentum) :
    bill (fun D => φ D * g D) D ≤ 2*C * (g D - φ D * dStar D)^2 +
      2 * (N D^2*(1+‖D‖)*(φ D^2-1)^2) := by
  have hk := K_pos D
  have he : N D + φ D * g D * K D =
      φ D * K D * (g D-φ D*dStar D) - N D*(φ D^2-1) := by rw [dStar]; field_simp;ring
  have hh (a b : ℝ) : (a-b)^2 ≤ 2*a^2+2*b^2 := by nlinarith only [sq_nonneg (a+b)]
  rw [bill,he]
  refine (mul_le_mul_of_nonneg_right (hh _ _) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (hs D) (sq_nonneg (g D - φ D * dStar D))]

theorem dense {ε : ℝ} (hε : 0 < ε) : ∃ d, Profile d ∧ (∫ D, bill d D) ≤ ε := by
  obtain ⟨φ,hφ,he⟩ := SmoothCut.exhaust offAxes_open
  have hpow (n) (x) : φ n x ^ 2 ∈ Set.Icc (0:ℝ) 1 := by
    have h := (hφ n).2.2.2 x
    exact ⟨sq_nonneg _,by nlinarith [h.1,h.2]⟩
  have ha : ∀ᵐ x : Momentum, ∀ᶠ n in atTop, φ n x ^ 2 = 1 := by
    filter_upwards [offAxes_ae] with x hx
    filter_upwards [he x hx] with n hn
    simp [hn]
  obtain ⟨hi,ht⟩ := SmoothCut.tail initial
    (fun n => (hφ n).1.continuous.pow 2) hpow ha
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε/4 by positivity))).exists
  obtain ⟨hu,hc,hs,hr⟩ := hφ m
  obtain ⟨C,hC,hC'⟩ := cap hu.continuous hc
  have hd : ∀ D, |dStar D| ≤ 2 := fun D => by
    rw [abs_of_nonpos (dStar_bounds D).2]
    linarith [(dStar_bounds D).1]
  have hf := SmoothCut.trim (μ := 𝕍) dStar_measurable hd hu.continuous hc
  obtain ⟨g,hg,hc',hg'⟩ := SmoothCut.approximate hf (show 0 < ε/(4*C) by positivity)
  have hp : Profile (fun x => φ m x * g x) :=
    ⟨hu.mul hg,hc.mul_right,tsupport_mul_subset_left.trans hs⟩
  refine ⟨_,hp,?_⟩
  have hl : MemLp g 2 (𝕍 : Measure Momentum) := hg.continuous.memLp_of_hasCompactSupport hc'
  have hh := SmoothCut.square (hl.sub hf)
  refine (integral_mono (test hp.1.continuous hp.2.1)
    ((hh.const_mul (2*C)).add ((hi m).const_mul 2)) (avg_bound (φ m) g hC')).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hh.const_mul _) ((hi m).const_mul _),integral_const_mul,integral_const_mul]
  simp only [Pi.sub_apply]
  linarith only [(le_div_iff₀ (by positivity : 0 < 4*C)).mp hg',hm]

theorem approach {ε : ℝ} (hε : 0 < ε) :
    ∃ d, Profile d ∧ amount d ≤ ε ∧ LZ.B ≤ Balance.price d ∧ Balance.price d ≤ LZ.B + ε := by
  let v := min ε (2*smallK*ε)
  have hk := smallK_pos
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨d,hd,hh⟩ := dense (show 0 < v*(2*π)^2 by positivity)
  have ht : amount d ≤ v := (div_le_iff₀ (by positivity : 0 < (2*π)^2)).mpr hh
  refine ⟨d,hd,ht.trans (min_le_left ..),Balance.infimum.1 ⟨d,hd,rfl⟩,?_⟩
  have hz := (finite_gap hd).trans (ht.trans (min_le_right ..))
  linarith only [le_of_mul_le_mul_left hz (by positivity : 0 < 2*smallK)]

end Feather
end Moat
