module

public import Moat.OffsetArea

/-! # A uniform Taylor estimate for both shifted legs on the expanding offset plane
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Offset

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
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

def closeToTip (x w : ℝ) (j : Site L) := ‖location w j‖ ≤ 1/x^7

omit [NeZero L] in
theorem scaled (hw : 0 < w) (j : Site L) : land j = w • location w j :=
  (smul_inv_smul₀ hw.ne' (land j)).symm

omit [NeZero L] in
theorem near (h : Scale x L α B w) (hj : closeToTip x w j) : ‖land j‖ ≤ x^793 := by
  have hx := h.pos
  rw [scaled h.width j,norm_smul,Real.norm_eq_abs,abs_of_pos h.width]
  exact (mul_le_mul h.high hj (norm_nonneg _) (pow_nonneg hx.le _)).trans_eq (by field_simp)

theorem range (h : Scale x L α B w) (hj : closeToTip x w j) (hv : D ∈ plane w j) :
    ‖D‖ ≤ 2/x^7 := by
  have hh := norm_le_norm_sub_add D (location w j)
  rw [norm_sub_rev] at hh
  have he : 1 ≤ 1/x^7 := (one_le_div (pow_pos h.pos _)).mpr (h.cap _)
  unfold closeToTip at hj
  linarith only [hh,hj,close h hv,h.cap 36,he,show 2/x^7=2*(1/x^7) by ring]

theorem linearize (h : Scale x L α B w) (hj : closeToTip x w j)
    (hv : D ∈ plane w j) {p q : Momentum} (hp : ‖p-q‖ ≤ x^320) :
    |g (p+land j)/w - g p/w - LZ.shift D q| ≤ x^35 := by
  have hx := h.pos
  have hw := h.width
  have he := g_mixed q (p-q) (land j)
  rw [add_sub_cancel] at he
  have hh : Mid.linear q (land j) = w*LZ.shift (location w j) q := by
    rw [scaled hw]
    simp only [Mid.linear,LZ.shift,grad,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [hh] at he
  have ha : |g (p+land j)/w-g p/w-LZ.shift (location w j) q| ≤ x^36 := by
    rw [←sub_div,show LZ.shift (location w j) q = w * LZ.shift (location w j) q / w
      from (mul_div_cancel_left₀ _ hw.ne').symm,←sub_div,abs_div,abs_of_pos hw,div_le_iff₀ hw]
    refine he.trans ?_
    have hu : ‖land j‖ + ‖p-q‖ ≤ 2*x^320 := by
      linarith only [near h hj,hp,h.mono (i:=320) (j:=793)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
      (near h hj) (norm_nonneg _) (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.low (pow_nonneg hx.le 36))
    rw [show 2*(2*x^320)*x^793 = 4*x^1113 by ring,←pow_add]
    exact h.drop
  have hb := shift_bound q (location w j - D)
  rw [show LZ.shift (location w j-D) q = LZ.shift (location w j) q - LZ.shift D q by
    simp only [LZ.shift,Prod.fst_sub,Prod.snd_sub];ring] at hb
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb,close h hv,h.drop (i:=35) (j:=36) (C:=3)]

end Offset
end Moat
